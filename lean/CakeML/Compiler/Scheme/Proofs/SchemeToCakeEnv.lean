import CakeML.Prelude.M21LibraryB
import CakeML.Compiler.Scheme.Proofs.SchemeToCakeEnvDefs
import CakeML.Compiler.Scheme.SchemeAst
import CakeML.Compiler.Scheme.SchemeSemantics
import CakeML.Compiler.Scheme.SchemeToCake
import CakeML.Translator.MlProg
import CakeML.Compiler.Scheme.Proofs.SchemeSemanticsProps
import CakeML.Semantics.Ast
import CakeML.Semantics.Evaluate
import CakeML.Semantics.Proofs.EvaluateProps
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.Namespace
import CakeML.Semantics.PrimTypes
import CakeML.Semantics.Proofs.NamespaceProps
import CakeML.Translator.EvaluateDec
import CakeML.Semantics.Ffi.Ffi
import CakeML.Basis.Pure.Mlstring

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace scheme_to_cake_env
open HOL
open ast (AallocFixed App Arith Asub Con Equality Fun Ident IntLit IntT Let Lit Mat Opapp Pany Pcon Pvar StrLit arith dec exp op pat prim_type)
open evaluate_dec (evaluate_dec_list)
open ffi (ffi_state)
open ml_prog (empty_env init_env init_state merge_env write_cons)
open mlstring (implode mlstring)
open semanticPrimitives (Closure Recclosure Rval TypeStamp result sem_env source_eval_state stamp state store_v v)

/- HOL4: helper -/
theorem scheme_decs_cons {α : Type} (st st1 st2 : state α) (env : sem_env v) (d : dec) (ds : List dec) (e1 e2 : sem_env v) :
    evaluate_dec_list st env [d] = (st1, Rval e1) →
      evaluate_dec_list st1 (semanticPrimitives.extend_dec_env e1 env) ds = (st2, Rval e2) →
        evaluate_dec_list st env (d :: ds) = (st2, Rval (semanticPrimitives.extend_dec_env e2 e1)) := by
  intro h1 h2
  rw [evaluate_dec.evaluate_dec_list_cons, h1]
  simp only [h2]
  rfl

/- HOL4: helper -/
theorem scheme_decs_dtype {α : Type} (st : state α) (k m : Nat) (env : sem_env v) (l : ast.locs) (tds) :
    EVERY semanticPrimitives.check_dup_ctors tds → k + LENGTH tds = m →
      evaluate_dec_list { st with next_type_stamp := k } env [ast.dec.Dtype l tds] =
        ({ st with next_type_stamp := m }, Rval { v := «namespace».nsEmpty, c := semanticPrimitives.build_tdefs k tds }) := by
  intro h hm
  rw [evaluate_dec_list, if_pos h, ← hm]

/- HOL4: helper -/
theorem scheme_decs_dletrec {α : Type} (st : state α) (env : sem_env v) (l : ast.locs) (funs : List (mlstring × mlstring × ast.exp)) :
    ALL_DISTINCT (MAP (fun (x, _y, _z) => x) funs) →
      evaluate_dec_list st env [ast.dec.Dletrec l funs] =
        (st, Rval { v := semanticPrimitives.build_rec_env funs env «namespace».nsEmpty, c := «namespace».nsEmpty }) := by
  intro h
  rw [evaluate_dec_list, if_pos h]

/- HOL4: helper -/
theorem scheme_decs_dlet {α : Type} (st : state α) (env : sem_env v) (l : ast.locs) (x y : mlstring) (b : ast.exp) :
    evaluate_dec_list st env [ast.dec.Dlet l (Pvar x) (Fun y b)] =
      (st, Rval { v := «namespace».nsBind x (Closure env y b) «namespace».nsEmpty, c := «namespace».nsEmpty }) := by
  rw [evaluate_dec_list, if_pos (by simp [ALL_DISTINCT, ast.pat_bindings])]
  simp [evaluate.evaluate_def, semanticPrimitives.pmatch, HD, «namespace».alist_to_ns, «namespace».nsBind, «namespace».nsEmpty]

/- HOL4: ∃ck1 ck2.
    evaluate_dec_list (init_state ffi with <|clock := ck1; ptr_eq_oracle := po|>) init_env scheme_init =
    (scheme_to_cake_env_st_1 (ffi,po) with clock := ck2,Rval scheme_to_cake_env_env_13) -/
set_option maxHeartbeats 4000000 in
theorem evaluate_decs_scheme_init_thm {α : Type} [Nonempty α] (po : Nat → Nat → Prop) (ffi : ffi_state α) :
    ∃ ck1 ck2,
      evaluate_dec_list { init_state ffi with clock := ck1, ptr_eq_oracle := po } init_env scheme_init =
        ({ scheme_to_cake_env_st_1 (ffi, po) with clock := ck2 }, Rval scheme_to_cake_env_env_13) := by
  have key : ∃ st' R, evaluate_dec_list { init_state ffi with clock := 0, ptr_eq_oracle := po } init_env scheme_init = (st', Rval R) ∧
      st' = { scheme_to_cake_env_st_1 (ffi, po) with clock := 0 } ∧ R = scheme_to_cake_env_env_13 := by
    apply Exists.intro
    apply Exists.intro
    refine And.intro ?h (And.intro ?_ ?_)
    case h =>
      unfold scheme_init scheme_to_cake.scheme_basis_types scheme_to_cake.scheme_basis scheme_to_cake.scheme_basis_list
        scheme_to_cake.scheme_basis_app
      simp only [APPEND, List.cons_append, List.nil_append]
      apply scheme_decs_cons _ _ _ _ _ _ _ _ (scheme_decs_dtype { init_state ffi with clock := 0, ptr_eq_oracle := po } 2 3 _ _ _ (by simp +decide [EVERY, semanticPrimitives.check_dup_ctors, ALL_DISTINCT, MAP]) rfl)
      apply scheme_decs_cons _ _ _ _ _ _ _ _ (scheme_decs_dtype { init_state ffi with clock := 0, ptr_eq_oracle := po } 3 4 _ _ _ (by simp +decide [EVERY, semanticPrimitives.check_dup_ctors, ALL_DISTINCT, MAP]) rfl)
      apply scheme_decs_cons _ _ _ _ _ _ _ _ (scheme_decs_dtype { init_state ffi with clock := 0, ptr_eq_oracle := po } 4 5 _ _ _ (by simp +decide [EVERY, semanticPrimitives.check_dup_ctors, ALL_DISTINCT, MAP]) rfl)
      repeat' (first
        | apply scheme_decs_cons _ _ _ _ _ _ _ _ (scheme_decs_dletrec _ _ _ _ (by simp +decide [ALL_DISTINCT, MAP, mlstring.implode]))
        | apply scheme_decs_cons _ _ _ _ _ _ _ _ (scheme_decs_dlet _ _ _ _ _ _))
      rw [evaluate_dec_list]
    · rfl
    · rfl
  obtain ⟨st', R, h, rfl, rfl⟩ := key
  exact ⟨0, 0, h⟩

/- HOL4: sadd_v =
  Recclosure (merge_env scheme_to_cake_env_env_1 init_env)
    [(«sadd»,«k»,
      Fun «n»
        (Fun «ts»
           (Mat (Var (Short «ts»))
              [(Pcon (SOME (Short «[]»)) [],App Opapp [Var (Short «k»); Con (SOME (Short «SNum»)) [Var (Short «n»)]]);
               (Pcon (SOME (Short «::»)) [Pvar «t»; Pvar «ts'»],
                Mat (Var (Short «t»))
                  [(Pcon (SOME (Short «SNum»)) [Pvar «tn»],
                    App Opapp
                      [App Opapp
                         [App Opapp [Var (Short «sadd»); Var (Short «k»)];
                          App (Arith Add IntT) [Var (Short «n»); Var (Short «tn»)]]; Var (Short «ts'»)]);
                   (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arith-op applied to non-number»)])])])))] «sadd» ∧
  smul_v =
  Recclosure (merge_env scheme_to_cake_env_env_2 init_env)
    [(«smul»,«k»,
      Fun «n»
        (Fun «ts»
           (Mat (Var (Short «ts»))
              [(Pcon (SOME (Short «[]»)) [],App Opapp [Var (Short «k»); Con (SOME (Short «SNum»)) [Var (Short «n»)]]);
               (Pcon (SOME (Short «::»)) [Pvar «t»; Pvar «ts'»],
                Mat (Var (Short «t»))
                  [(Pcon (SOME (Short «SNum»)) [Pvar «tn»],
                    App Opapp
                      [App Opapp
                         [App Opapp [Var (Short «smul»); Var (Short «k»)];
                          App (Arith Mul IntT) [Var (Short «n»); Var (Short «tn»)]]; Var (Short «ts'»)]);
                   (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arith-op applied to non-number»)])])])))] «smul» ∧
  sminus_v =
  Closure (merge_env scheme_to_cake_env_env_3 init_env) «k»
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
               (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arith-op applied to non-number»)])])])) ∧
  seqv_v =
  Closure (merge_env scheme_to_cake_env_env_4 init_env) «k»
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
                           (Pany,App Opapp [Var (Short «k»); Con (SOME (Short «SBool»)) [Con (SOME (Short «False»)) []]])]);
                       (Pcon (SOME (Short «SBool»)) [Pvar «b»],
                        Mat (Var (Short «t2»))
                          [(Pcon (SOME (Short «SBool»)) [Pvar «b'»],
                            App Opapp
                              [Var (Short «k»);
                               Con (SOME (Short «SBool»)) [App Equality [Var (Short «b»); Var (Short «b'»)]]]);
                           (Pany,App Opapp [Var (Short «k»); Con (SOME (Short «SBool»)) [Con (SOME (Short «False»)) []]])]);
                       (Pany,App Opapp [Var (Short «k»); Con (SOME (Short «SBool»)) [Con (SOME (Short «False»)) []]])]);
                   (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)])])])])) ∧
  cons_v =
  Closure (merge_env scheme_to_cake_env_env_5 init_env) «k»
    (Fun «ts»
       (Mat (Var (Short «ts»))
          [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)]);
           (Pcon (SOME (Short «::»)) [Pvar «t1»; Pvar «ts'»],
            Mat (Var (Short «ts'»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)]);
               (Pcon (SOME (Short «::»)) [Pvar «t2»; Pvar «ts''»],
                Mat (Var (Short «ts''»))
                  [(Pcon (SOME (Short «[]»)) [],
                    Let (SOME «t») (Con (SOME (Short «PairP»)) [App AallocFixed [Var (Short «t1»); Var (Short «t2»)]])
                      (App Opapp [Var (Short «k»); Var (Short «t»)]));
                   (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)])])])])) ∧
  car_v =
  Closure (merge_env scheme_to_cake_env_env_6 init_env) «k»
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
               (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)])])])) ∧
  cdr_v =
  Closure (merge_env scheme_to_cake_env_env_7 init_env) «k»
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
               (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)])])])) ∧
  isnull_v =
  Closure (merge_env scheme_to_cake_env_env_8 init_env) «k»
    (Fun «ts»
       (Mat (Var (Short «ts»))
          [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)]);
           (Pcon (SOME (Short «::»)) [Pvar «t»; Pvar «ts'»],
            Mat (Var (Short «ts'»))
              [(Pcon (SOME (Short «[]»)) [],
                Mat (Var (Short «t»))
                  [(Pcon (SOME (Short «Null»)) [],
                    App Opapp [Var (Short «k»); Con (SOME (Short «SBool»)) [Con (SOME (Short «True»)) []]]);
                   (Pany,App Opapp [Var (Short «k»); Con (SOME (Short «SBool»)) [Con (SOME (Short «False»)) []]])]);
               (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)])])])) ∧
  ispair_v =
  Closure (merge_env scheme_to_cake_env_env_9 init_env) «k»
    (Fun «ts»
       (Mat (Var (Short «ts»))
          [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)]);
           (Pcon (SOME (Short «::»)) [Pvar «t»; Pvar «ts'»],
            Mat (Var (Short «ts'»))
              [(Pcon (SOME (Short «[]»)) [],
                Mat (Var (Short «t»))
                  [(Pcon (SOME (Short «PairP»)) [Pany],
                    App Opapp [Var (Short «k»); Con (SOME (Short «SBool»)) [Con (SOME (Short «True»)) []]]);
                   (Pany,App Opapp [Var (Short «k»); Con (SOME (Short «SBool»)) [Con (SOME (Short «False»)) []]])]);
               (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)])])])) ∧
  throw_v =
  Closure (merge_env scheme_to_cake_env_env_10 init_env) «k»
    (Fun «ts»
       (Mat (Var (Short «ts»))
          [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)]);
           (Pcon (SOME (Short «::»)) [Pvar «t»; Pvar «ts'»],
            Mat (Var (Short «ts'»))
              [(Pcon (SOME (Short «[]»)) [],App Opapp [Var (Short «k»); Var (Short «t»)]);
               (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)])])])) ∧
  allocate_list_v =
  Recclosure (merge_env scheme_to_cake_env_env_11 init_env)
    [(«allocate_list»,«ts»,
      Mat (Var (Short «ts»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Null»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «t»; Pvar «ts'»],
          Con (SOME (Short «PairP»))
            [App AallocFixed [Var (Short «t»); App Opapp [Var (Short «allocate_list»); Var (Short «ts'»)]]])])]
    «allocate_list» ∧
  app_v =
  Recclosure (merge_env scheme_to_cake_env_env_12 init_env)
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
            (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «SEqv»)) []],App Opapp [Var (Short «seqv»); Var (Short «k»)]);
            (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «Cons»)) []],App Opapp [Var (Short «cons»); Var (Short «k»)]);
            (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «Car»)) []],App Opapp [Var (Short «car»); Var (Short «k»)]);
            (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «Cdr»)) []],App Opapp [Var (Short «cdr»); Var (Short «k»)]);
            (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «IsNull»)) []],
             App Opapp [Var (Short «isnull»); Var (Short «k»)]);
            (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «IsPair»)) []],
             App Opapp [Var (Short «ispair»); Var (Short «k»)]);
            (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «CallCC»)) []],
             App Opapp [Var (Short «callcc»); Var (Short «k»)]);
            (Pcon (SOME (Short «Proc»)) [Pvar «e»],App Opapp [Var (Short «e»); Var (Short «k»)]);
            (Pcon (SOME (Short «Throw»)) [Pvar «k'»],App Opapp [Var (Short «throw»); Var (Short «k'»)]);
            (Pany,Fun «_» (Con (SOME (Short «Ex»)) [Lit (StrLit «Not a procedure»)]))]))] «app» ∧
  callcc_v =
  Recclosure (merge_env scheme_to_cake_env_env_12 init_env)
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
            (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «SEqv»)) []],App Opapp [Var (Short «seqv»); Var (Short «k»)]);
            (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «Cons»)) []],App Opapp [Var (Short «cons»); Var (Short «k»)]);
            (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «Car»)) []],App Opapp [Var (Short «car»); Var (Short «k»)]);
            (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «Cdr»)) []],App Opapp [Var (Short «cdr»); Var (Short «k»)]);
            (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «IsNull»)) []],
             App Opapp [Var (Short «isnull»); Var (Short «k»)]);
            (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «IsPair»)) []],
             App Opapp [Var (Short «ispair»); Var (Short «k»)]);
            (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «CallCC»)) []],
             App Opapp [Var (Short «callcc»); Var (Short «k»)]);
            (Pcon (SOME (Short «Proc»)) [Pvar «e»],App Opapp [Var (Short «e»); Var (Short «k»)]);
            (Pcon (SOME (Short «Throw»)) [Pvar «k'»],App Opapp [Var (Short «throw»); Var (Short «k'»)]);
            (Pany,Fun «_» (Con (SOME (Short «Ex»)) [Lit (StrLit «Not a procedure»)]))]))] «callcc» -/
theorem scheme_init_v_defs :
    sadd_v =
        Recclosure (merge_env scheme_to_cake_env_env_1 init_env)
          [(implode (lit "sadd"), implode (lit "k"),
              Fun (implode (lit "n"))
                (Fun (implode (lit "ts"))
                  (Mat (Ident («namespace».Short (implode (lit "ts"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        App Opapp
                          [Ident («namespace».Short (implode (lit "k"))),
                            Con (some («namespace».Short (implode (lit "SNum"))))
                              [Ident («namespace».Short (implode (lit "n")))]]),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
                        Mat (Ident («namespace».Short (implode (lit "t"))))
                          [(Pcon (some («namespace».Short (implode (lit "SNum")))) [Pvar (implode (lit "tn"))],
                              App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "sadd"))),
                                          Ident («namespace».Short (implode (lit "k")))],
                                      App (Arith ast.Add IntT)
                                        [Ident («namespace».Short (implode (lit "n"))),
                                          Ident («namespace».Short (implode (lit "tn")))]],
                                  Ident («namespace».Short (implode (lit "ts'")))]),
                            (Pany,
                              Con (some («namespace».Short (implode (lit "Ex"))))
                                [Lit (StrLit (implode (lit "Arith-op applied to non-number")))])])])))]
          (implode (lit "sadd")) ∧
      smul_v =
          Recclosure (merge_env scheme_to_cake_env_env_2 init_env)
            [(implode (lit "smul"), implode (lit "k"),
                Fun (implode (lit "n"))
                  (Fun (implode (lit "ts"))
                    (Mat (Ident («namespace».Short (implode (lit "ts"))))
                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "k"))),
                              Con (some («namespace».Short (implode (lit "SNum"))))
                                [Ident («namespace».Short (implode (lit "n")))]]),
                        (Pcon (some («namespace».Short (implode (lit "::"))))
                            [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
                          Mat (Ident («namespace».Short (implode (lit "t"))))
                            [(Pcon (some («namespace».Short (implode (lit "SNum")))) [Pvar (implode (lit "tn"))],
                                App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "smul"))),
                                            Ident («namespace».Short (implode (lit "k")))],
                                        App (Arith ast.Mul IntT)
                                          [Ident («namespace».Short (implode (lit "n"))),
                                            Ident («namespace».Short (implode (lit "tn")))]],
                                    Ident («namespace».Short (implode (lit "ts'")))]),
                              (Pany,
                                Con (some («namespace».Short (implode (lit "Ex"))))
                                  [Lit (StrLit (implode (lit "Arith-op applied to non-number")))])])])))]
            (implode (lit "smul")) ∧
        sminus_v =
            Closure (merge_env scheme_to_cake_env_env_3 init_env) (implode (lit "k"))
              (Fun (implode (lit "ts"))
                (Mat (Ident («namespace».Short (implode (lit "ts"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Con (some («namespace».Short (implode (lit "Ex"))))
                        [Lit (StrLit (implode (lit "Arity mismatch")))]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
                      Mat (Ident («namespace».Short (implode (lit "t"))))
                        [(Pcon (some («namespace».Short (implode (lit "SNum")))) [Pvar (implode (lit "n"))],
                            Mat (Ident («namespace».Short (implode (lit "ts'"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "k"))),
                                      Con (some («namespace».Short (implode (lit "SNum"))))
                                        [App (Arith ast.Sub IntT)
                                            [Lit (IntLit (int_of_num 0)),
                                              Ident («namespace».Short (implode (lit "n")))]]]),
                                (Pany,
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "sadd"))),
                                              Fun (implode (lit "t"))
                                                (Mat (Ident («namespace».Short (implode (lit "t"))))
                                                  [(Pcon (some («namespace».Short (implode (lit "SNum"))))
                                                        [Pvar (implode (lit "m"))],
                                                      App Opapp
                                                        [Ident («namespace».Short (implode (lit "k"))),
                                                          Con (some («namespace».Short (implode (lit "SNum"))))
                                                            [App (Arith ast.Sub IntT)
                                                                [Ident («namespace».Short (implode (lit "n"))),
                                                                  Ident («namespace».Short (implode (lit "m")))]]]),
                                                    (Pany,
                                                      App Opapp
                                                        [Ident («namespace».Short (implode (lit "k"))),
                                                          Ident («namespace».Short (implode (lit "t")))])])],
                                          Lit (IntLit (int_of_num 0))],
                                      Ident («namespace».Short (implode (lit "ts'")))])]),
                          (Pany,
                            Con (some («namespace».Short (implode (lit "Ex"))))
                              [Lit (StrLit (implode (lit "Arith-op applied to non-number")))])])])) ∧
          seqv_v =
              Closure (merge_env scheme_to_cake_env_env_4 init_env) (implode (lit "k"))
                (Fun (implode (lit "ts"))
                  (Mat (Ident («namespace».Short (implode (lit "ts"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        Con (some («namespace».Short (implode (lit "Ex"))))
                          [Lit (StrLit (implode (lit "Arity mismatch")))]),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "t1")), Pvar (implode (lit "ts'"))],
                        Mat (Ident («namespace».Short (implode (lit "ts'"))))
                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                              Con (some («namespace».Short (implode (lit "Ex"))))
                                [Lit (StrLit (implode (lit "Arity mismatch")))]),
                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                [Pvar (implode (lit "t2")), Pvar (implode (lit "ts''"))],
                              Mat (Ident («namespace».Short (implode (lit "ts''"))))
                                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                    Mat (Ident («namespace».Short (implode (lit "t1"))))
                                      [(Pcon (some («namespace».Short (implode (lit "SNum")))) [Pvar (implode (lit "n"))],
                                          Mat (Ident («namespace».Short (implode (lit "t2"))))
                                            [(Pcon (some («namespace».Short (implode (lit "SNum"))))
                                                  [Pvar (implode (lit "m"))],
                                                App Opapp
                                                  [Ident («namespace».Short (implode (lit "k"))),
                                                    Con (some («namespace».Short (implode (lit "SBool"))))
                                                      [App Equality
                                                          [Ident («namespace».Short (implode (lit "n"))),
                                                            Ident («namespace».Short (implode (lit "m")))]]]),
                                              (Pany,
                                                App Opapp
                                                  [Ident («namespace».Short (implode (lit "k"))),
                                                    Con (some («namespace».Short (implode (lit "SBool"))))
                                                      [Con (some («namespace».Short (implode (lit "False")))) []]])]),
                                        (Pcon (some («namespace».Short (implode (lit "SBool"))))
                                            [Pvar (implode (lit "b"))],
                                          Mat (Ident («namespace».Short (implode (lit "t2"))))
                                            [(Pcon (some («namespace».Short (implode (lit "SBool"))))
                                                  [Pvar (implode (lit "b'"))],
                                                App Opapp
                                                  [Ident («namespace».Short (implode (lit "k"))),
                                                    Con (some («namespace».Short (implode (lit "SBool"))))
                                                      [App Equality
                                                          [Ident («namespace».Short (implode (lit "b"))),
                                                            Ident («namespace».Short (implode (lit "b'")))]]]),
                                              (Pany,
                                                App Opapp
                                                  [Ident («namespace».Short (implode (lit "k"))),
                                                    Con (some («namespace».Short (implode (lit "SBool"))))
                                                      [Con (some («namespace».Short (implode (lit "False")))) []]])]),
                                        (Pany,
                                          App Opapp
                                            [Ident («namespace».Short (implode (lit "k"))),
                                              Con (some («namespace».Short (implode (lit "SBool"))))
                                                [Con (some («namespace».Short (implode (lit "False")))) []]])]),
                                  (Pany,
                                    Con (some («namespace».Short (implode (lit "Ex"))))
                                      [Lit (StrLit (implode (lit "Arity mismatch")))])])])])) ∧
            cons_v =
                Closure (merge_env scheme_to_cake_env_env_5 init_env) (implode (lit "k"))
                  (Fun (implode (lit "ts"))
                    (Mat (Ident («namespace».Short (implode (lit "ts"))))
                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                          Con (some («namespace».Short (implode (lit "Ex"))))
                            [Lit (StrLit (implode (lit "Arity mismatch")))]),
                        (Pcon (some («namespace».Short (implode (lit "::"))))
                            [Pvar (implode (lit "t1")), Pvar (implode (lit "ts'"))],
                          Mat (Ident («namespace».Short (implode (lit "ts'"))))
                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                Con (some («namespace».Short (implode (lit "Ex"))))
                                  [Lit (StrLit (implode (lit "Arity mismatch")))]),
                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                  [Pvar (implode (lit "t2")), Pvar (implode (lit "ts''"))],
                                Mat (Ident («namespace».Short (implode (lit "ts''"))))
                                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                      Let (some (implode (lit "t")))
                                        (Con (some («namespace».Short (implode (lit "PairP"))))
                                          [App AallocFixed
                                              [Ident («namespace».Short (implode (lit "t1"))),
                                                Ident («namespace».Short (implode (lit "t2")))]])
                                        (App Opapp
                                          [Ident («namespace».Short (implode (lit "k"))),
                                            Ident («namespace».Short (implode (lit "t")))])),
                                    (Pany,
                                      Con (some («namespace».Short (implode (lit "Ex"))))
                                        [Lit (StrLit (implode (lit "Arity mismatch")))])])])])) ∧
              car_v =
                  Closure (merge_env scheme_to_cake_env_env_6 init_env) (implode (lit "k"))
                    (Fun (implode (lit "ts"))
                      (Mat (Ident («namespace».Short (implode (lit "ts"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            Con (some («namespace».Short (implode (lit "Ex"))))
                              [Lit (StrLit (implode (lit "Arity mismatch")))]),
                          (Pcon (some («namespace».Short (implode (lit "::"))))
                              [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
                            Mat (Ident («namespace».Short (implode (lit "ts'"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Mat (Ident («namespace».Short (implode (lit "t"))))
                                    [(Pcon (some («namespace».Short (implode (lit "PairP")))) [Pvar (implode (lit "pp"))],
                                        Let (some (implode (lit "t")))
                                          (App Asub
                                            [Ident («namespace».Short (implode (lit "pp"))), Lit (IntLit (int_of_num 0))])
                                          (App Opapp
                                            [Ident («namespace».Short (implode (lit "k"))),
                                              Ident («namespace».Short (implode (lit "t")))])),
                                      (Pany,
                                        Con (some («namespace».Short (implode (lit "Ex"))))
                                          [Lit (StrLit (implode (lit "Can't take car of non-pair")))])]),
                                (Pany,
                                  Con (some («namespace».Short (implode (lit "Ex"))))
                                    [Lit (StrLit (implode (lit "Arity mismatch")))])])])) ∧
                cdr_v =
                    Closure (merge_env scheme_to_cake_env_env_7 init_env) (implode (lit "k"))
                      (Fun (implode (lit "ts"))
                        (Mat (Ident («namespace».Short (implode (lit "ts"))))
                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                              Con (some («namespace».Short (implode (lit "Ex"))))
                                [Lit (StrLit (implode (lit "Arity mismatch")))]),
                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
                              Mat (Ident («namespace».Short (implode (lit "ts'"))))
                                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                    Mat (Ident («namespace».Short (implode (lit "t"))))
                                      [(Pcon (some («namespace».Short (implode (lit "PairP"))))
                                            [Pvar (implode (lit "pp"))],
                                          Let (some (implode (lit "t")))
                                            (App Asub
                                              [Ident («namespace».Short (implode (lit "pp"))),
                                                Lit (IntLit (int_of_num 1))])
                                            (App Opapp
                                              [Ident («namespace».Short (implode (lit "k"))),
                                                Ident («namespace».Short (implode (lit "t")))])),
                                        (Pany,
                                          Con (some («namespace».Short (implode (lit "Ex"))))
                                            [Lit (StrLit (implode (lit "Can't take cdr of non-pair")))])]),
                                  (Pany,
                                    Con (some («namespace».Short (implode (lit "Ex"))))
                                      [Lit (StrLit (implode (lit "Arity mismatch")))])])])) ∧
                  isnull_v =
                      Closure (merge_env scheme_to_cake_env_env_8 init_env) (implode (lit "k"))
                        (Fun (implode (lit "ts"))
                          (Mat (Ident («namespace».Short (implode (lit "ts"))))
                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                Con (some («namespace».Short (implode (lit "Ex"))))
                                  [Lit (StrLit (implode (lit "Arity mismatch")))]),
                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                  [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
                                Mat (Ident («namespace».Short (implode (lit "ts'"))))
                                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                      Mat (Ident («namespace».Short (implode (lit "t"))))
                                        [(Pcon (some («namespace».Short (implode (lit "Null")))) [],
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "k"))),
                                                Con (some («namespace».Short (implode (lit "SBool"))))
                                                  [Con (some («namespace».Short (implode (lit "True")))) []]]),
                                          (Pany,
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "k"))),
                                                Con (some («namespace».Short (implode (lit "SBool"))))
                                                  [Con (some («namespace».Short (implode (lit "False")))) []]])]),
                                    (Pany,
                                      Con (some («namespace».Short (implode (lit "Ex"))))
                                        [Lit (StrLit (implode (lit "Arity mismatch")))])])])) ∧
                    ispair_v =
                        Closure (merge_env scheme_to_cake_env_env_9 init_env) (implode (lit "k"))
                          (Fun (implode (lit "ts"))
                            (Mat (Ident («namespace».Short (implode (lit "ts"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con (some («namespace».Short (implode (lit "Ex"))))
                                    [Lit (StrLit (implode (lit "Arity mismatch")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
                                  Mat (Ident («namespace».Short (implode (lit "ts'"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        Mat (Ident («namespace».Short (implode (lit "t"))))
                                          [(Pcon (some («namespace».Short (implode (lit "PairP")))) [Pany],
                                              App Opapp
                                                [Ident («namespace».Short (implode (lit "k"))),
                                                  Con (some («namespace».Short (implode (lit "SBool"))))
                                                    [Con (some («namespace».Short (implode (lit "True")))) []]]),
                                            (Pany,
                                              App Opapp
                                                [Ident («namespace».Short (implode (lit "k"))),
                                                  Con (some («namespace».Short (implode (lit "SBool"))))
                                                    [Con (some («namespace».Short (implode (lit "False")))) []]])]),
                                      (Pany,
                                        Con (some («namespace».Short (implode (lit "Ex"))))
                                          [Lit (StrLit (implode (lit "Arity mismatch")))])])])) ∧
                      throw_v =
                          Closure (merge_env scheme_to_cake_env_env_10 init_env) (implode (lit "k"))
                            (Fun (implode (lit "ts"))
                              (Mat (Ident («namespace».Short (implode (lit "ts"))))
                                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                    Con (some («namespace».Short (implode (lit "Ex"))))
                                      [Lit (StrLit (implode (lit "Arity mismatch")))]),
                                  (Pcon (some («namespace».Short (implode (lit "::"))))
                                      [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
                                    Mat (Ident («namespace».Short (implode (lit "ts'"))))
                                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                          App Opapp
                                            [Ident («namespace».Short (implode (lit "k"))),
                                              Ident («namespace».Short (implode (lit "t")))]),
                                        (Pany,
                                          Con (some («namespace».Short (implode (lit "Ex"))))
                                            [Lit (StrLit (implode (lit "Arity mismatch")))])])])) ∧
                        allocate_list_v =
                            Recclosure (merge_env scheme_to_cake_env_env_11 init_env)
                              [(implode (lit "allocate_list"), implode (lit "ts"),
                                  Mat (Ident («namespace».Short (implode (lit "ts"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        Con (some («namespace».Short (implode (lit "Null")))) []),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
                                        Con (some («namespace».Short (implode (lit "PairP"))))
                                          [App AallocFixed
                                              [Ident («namespace».Short (implode (lit "t"))),
                                                App Opapp
                                                  [Ident («namespace».Short (implode (lit "allocate_list"))),
                                                    Ident («namespace».Short (implode (lit "ts'")))]]])])]
                              (implode (lit "allocate_list")) ∧
                          app_v =
                              Recclosure (merge_env scheme_to_cake_env_env_12 init_env)
                                [(implode (lit "callcc"), implode (lit "k"),
                                    Fun (implode (lit "ts"))
                                      (Mat (Ident («namespace».Short (implode (lit "ts"))))
                                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                            Con (some («namespace».Short (implode (lit "Ex"))))
                                              [Lit (StrLit (implode (lit "Arity mismatch")))]),
                                          (Pcon (some («namespace».Short (implode (lit "::"))))
                                              [Pvar (implode (lit "t")), Pvar (implode (lit "ts"))],
                                            Mat (Ident («namespace».Short (implode (lit "ts"))))
                                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                  Let (some (implode (lit "k'")))
                                                    (Fun (implode (lit "t0"))
                                                      (App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [Ident («namespace».Short (implode (lit "app"))),
                                                                  Ident («namespace».Short (implode (lit "k")))],
                                                              Ident («namespace».Short (implode (lit "t")))],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Ident («namespace».Short (implode (lit "t0"))),
                                                              Con (some («namespace».Short (implode (lit "[]")))) []]]))
                                                    (App Opapp
                                                      [Ident («namespace».Short (implode (lit "k'"))),
                                                        Con (some («namespace».Short (implode (lit "Throw"))))
                                                          [Ident («namespace».Short (implode (lit "k")))]])),
                                                (Pany,
                                                  Con (some («namespace».Short (implode (lit "Ex"))))
                                                    [Lit (StrLit (implode (lit "Arity mismatch")))])])])),
                                  (implode (lit "app"), implode (lit "k"),
                                    Fun (implode (lit "fn"))
                                      (Mat (Ident («namespace».Short (implode (lit "fn"))))
                                        [(Pcon (some («namespace».Short (implode (lit "Prim"))))
                                              [Pcon (some («namespace».Short (implode (lit "SAdd")))) []],
                                            App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "sadd"))),
                                                    Ident («namespace».Short (implode (lit "k")))],
                                                Lit (IntLit (int_of_num 0))]),
                                          (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                              [Pcon (some («namespace».Short (implode (lit "SMul")))) []],
                                            App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "smul"))),
                                                    Ident («namespace».Short (implode (lit "k")))],
                                                Lit (IntLit (int_of_num 1))]),
                                          (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                              [Pcon (some («namespace».Short (implode (lit "SMinus")))) []],
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "sminus"))),
                                                Ident («namespace».Short (implode (lit "k")))]),
                                          (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                              [Pcon (some («namespace».Short (implode (lit "SEqv")))) []],
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "seqv"))),
                                                Ident («namespace».Short (implode (lit "k")))]),
                                          (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                              [Pcon (some («namespace».Short (implode (lit "Cons")))) []],
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "cons"))),
                                                Ident («namespace».Short (implode (lit "k")))]),
                                          (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                              [Pcon (some («namespace».Short (implode (lit "Car")))) []],
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "car"))),
                                                Ident («namespace».Short (implode (lit "k")))]),
                                          (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                              [Pcon (some («namespace».Short (implode (lit "Cdr")))) []],
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "cdr"))),
                                                Ident («namespace».Short (implode (lit "k")))]),
                                          (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                              [Pcon (some («namespace».Short (implode (lit "IsNull")))) []],
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "isnull"))),
                                                Ident («namespace».Short (implode (lit "k")))]),
                                          (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                              [Pcon (some («namespace».Short (implode (lit "IsPair")))) []],
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "ispair"))),
                                                Ident («namespace».Short (implode (lit "k")))]),
                                          (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                              [Pcon (some («namespace».Short (implode (lit "CallCC")))) []],
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "callcc"))),
                                                Ident («namespace».Short (implode (lit "k")))]),
                                          (Pcon (some («namespace».Short (implode (lit "Proc"))))
                                              [Pvar (implode (lit "e"))],
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "e"))),
                                                Ident («namespace».Short (implode (lit "k")))]),
                                          (Pcon (some («namespace».Short (implode (lit "Throw"))))
                                              [Pvar (implode (lit "k'"))],
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "throw"))),
                                                Ident («namespace».Short (implode (lit "k'")))]),
                                          (Pany,
                                            Fun (implode (lit "_"))
                                              (Con (some («namespace».Short (implode (lit "Ex"))))
                                                [Lit (StrLit (implode (lit "Not a procedure")))]))]))]
                                (implode (lit "app")) ∧
                            callcc_v =
                              Recclosure (merge_env scheme_to_cake_env_env_12 init_env)
                                [(implode (lit "callcc"), implode (lit "k"),
                                    Fun (implode (lit "ts"))
                                      (Mat (Ident («namespace».Short (implode (lit "ts"))))
                                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                            Con (some («namespace».Short (implode (lit "Ex"))))
                                              [Lit (StrLit (implode (lit "Arity mismatch")))]),
                                          (Pcon (some («namespace».Short (implode (lit "::"))))
                                              [Pvar (implode (lit "t")), Pvar (implode (lit "ts"))],
                                            Mat (Ident («namespace».Short (implode (lit "ts"))))
                                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                  Let (some (implode (lit "k'")))
                                                    (Fun (implode (lit "t0"))
                                                      (App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [Ident («namespace».Short (implode (lit "app"))),
                                                                  Ident («namespace».Short (implode (lit "k")))],
                                                              Ident («namespace».Short (implode (lit "t")))],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Ident («namespace».Short (implode (lit "t0"))),
                                                              Con (some («namespace».Short (implode (lit "[]")))) []]]))
                                                    (App Opapp
                                                      [Ident («namespace».Short (implode (lit "k'"))),
                                                        Con (some («namespace».Short (implode (lit "Throw"))))
                                                          [Ident («namespace».Short (implode (lit "k")))]])),
                                                (Pany,
                                                  Con (some («namespace».Short (implode (lit "Ex"))))
                                                    [Lit (StrLit (implode (lit "Arity mismatch")))])])])),
                                  (implode (lit "app"), implode (lit "k"),
                                    Fun (implode (lit "fn"))
                                      (Mat (Ident («namespace».Short (implode (lit "fn"))))
                                        [(Pcon (some («namespace».Short (implode (lit "Prim"))))
                                              [Pcon (some («namespace».Short (implode (lit "SAdd")))) []],
                                            App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "sadd"))),
                                                    Ident («namespace».Short (implode (lit "k")))],
                                                Lit (IntLit (int_of_num 0))]),
                                          (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                              [Pcon (some («namespace».Short (implode (lit "SMul")))) []],
                                            App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "smul"))),
                                                    Ident («namespace».Short (implode (lit "k")))],
                                                Lit (IntLit (int_of_num 1))]),
                                          (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                              [Pcon (some («namespace».Short (implode (lit "SMinus")))) []],
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "sminus"))),
                                                Ident («namespace».Short (implode (lit "k")))]),
                                          (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                              [Pcon (some («namespace».Short (implode (lit "SEqv")))) []],
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "seqv"))),
                                                Ident («namespace».Short (implode (lit "k")))]),
                                          (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                              [Pcon (some («namespace».Short (implode (lit "Cons")))) []],
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "cons"))),
                                                Ident («namespace».Short (implode (lit "k")))]),
                                          (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                              [Pcon (some («namespace».Short (implode (lit "Car")))) []],
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "car"))),
                                                Ident («namespace».Short (implode (lit "k")))]),
                                          (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                              [Pcon (some («namespace».Short (implode (lit "Cdr")))) []],
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "cdr"))),
                                                Ident («namespace».Short (implode (lit "k")))]),
                                          (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                              [Pcon (some («namespace».Short (implode (lit "IsNull")))) []],
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "isnull"))),
                                                Ident («namespace».Short (implode (lit "k")))]),
                                          (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                              [Pcon (some («namespace».Short (implode (lit "IsPair")))) []],
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "ispair"))),
                                                Ident («namespace».Short (implode (lit "k")))]),
                                          (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                              [Pcon (some («namespace».Short (implode (lit "CallCC")))) []],
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "callcc"))),
                                                Ident («namespace».Short (implode (lit "k")))]),
                                          (Pcon (some («namespace».Short (implode (lit "Proc"))))
                                              [Pvar (implode (lit "e"))],
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "e"))),
                                                Ident («namespace».Short (implode (lit "k")))]),
                                          (Pcon (some («namespace».Short (implode (lit "Throw"))))
                                              [Pvar (implode (lit "k'"))],
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "throw"))),
                                                Ident («namespace».Short (implode (lit "k'")))]),
                                          (Pany,
                                            Fun (implode (lit "_"))
                                              (Con (some («namespace».Short (implode (lit "Ex"))))
                                                [Lit (StrLit (implode (lit "Not a procedure")))]))]))]
                                (implode (lit "callcc")) := by
  repeat' constructor

/- HOL4: scheme_to_cake_env_env_9 = scheme_to_cake_env_env_8 with v := nsBind «isnull» isnull_v scheme_to_cake_env_env_8.v ∧
  scheme_to_cake_env_env_8 = scheme_to_cake_env_env_7 with v := nsBind «cdr» cdr_v scheme_to_cake_env_env_7.v ∧
  scheme_to_cake_env_env_7 = scheme_to_cake_env_env_6 with v := nsBind «car» car_v scheme_to_cake_env_env_6.v ∧
  scheme_to_cake_env_env_6 = scheme_to_cake_env_env_5 with v := nsBind «cons» cons_v scheme_to_cake_env_env_5.v ∧
  scheme_to_cake_env_env_5 = scheme_to_cake_env_env_4 with v := nsBind «seqv» seqv_v scheme_to_cake_env_env_4.v ∧
  scheme_to_cake_env_env_4 = scheme_to_cake_env_env_3 with v := nsBind «sminus» sminus_v scheme_to_cake_env_env_3.v ∧
  scheme_to_cake_env_env_3 = scheme_to_cake_env_env_2 with v := nsBind «smul» smul_v scheme_to_cake_env_env_2.v ∧
  scheme_to_cake_env_env_2 = scheme_to_cake_env_env_1 with v := nsBind «sadd» sadd_v scheme_to_cake_env_env_1.v ∧
  scheme_to_cake_env_env_1 =
  write_cons «Throw» (1,TypeStamp «Throw» 4 8)
    (write_cons «Proc» (1,TypeStamp «Proc» 4 7)
       (write_cons «Ex» (1,TypeStamp «Ex» 4 6)
          (write_cons «Wrong» (1,TypeStamp «Wrong» 4 5)
             (write_cons «PairP» (1,TypeStamp «PairP» 4 4)
                (write_cons «Null» (0,TypeStamp «Null» 4 3)
                   (write_cons «Prim» (1,TypeStamp «Prim» 4 2)
                      (write_cons «SBool» (1,TypeStamp «SBool» 4 1)
                         (write_cons «SNum» (1,TypeStamp «SNum» 4 0) scheme_to_cake_env_env_0)))))))) ∧
  scheme_to_cake_env_env_13 =
  scheme_to_cake_env_env_12 with v := nsBind «callcc» callcc_v (nsBind «app» app_v scheme_to_cake_env_env_12.v) ∧
  scheme_to_cake_env_env_12 =
  scheme_to_cake_env_env_11 with v := nsBind «allocate_list» allocate_list_v scheme_to_cake_env_env_11.v ∧
  scheme_to_cake_env_env_11 = scheme_to_cake_env_env_10 with v := nsBind «throw» throw_v scheme_to_cake_env_env_10.v ∧
  scheme_to_cake_env_env_10 = scheme_to_cake_env_env_9 with v := nsBind «ispair» ispair_v scheme_to_cake_env_env_9.v ∧
  scheme_to_cake_env_env_0 =
  write_cons «IsPair» (0,TypeStamp «IsPair» 3 9)
    (write_cons «IsNull» (0,TypeStamp «IsNull» 3 8)
       (write_cons «Cdr» (0,TypeStamp «Cdr» 3 7)
          (write_cons «Car» (0,TypeStamp «Car» 3 6)
             (write_cons «Cons» (0,TypeStamp «Cons» 3 5)
                (write_cons «CallCC» (0,TypeStamp «CallCC» 3 4)
                   (write_cons «SEqv» (0,TypeStamp «SEqv» 3 3)
                      (write_cons «SMinus» (0,TypeStamp «SMinus» 3 2)
                         (write_cons «SMul» (0,TypeStamp «SMul» 3 1)
                            (write_cons «SAdd» (0,TypeStamp «SAdd» 3 0) scheme_to_cake_env_env))))))))) -/
theorem most_scheme_init_env_defs :
    scheme_to_cake_env_env_9 =
        { scheme_to_cake_env_env_8 with
          v := «namespace».nsBind (implode (lit "isnull")) isnull_v (sem_env.v scheme_to_cake_env_env_8) } ∧
      scheme_to_cake_env_env_8 =
          { scheme_to_cake_env_env_7 with
            v := «namespace».nsBind (implode (lit "cdr")) cdr_v (sem_env.v scheme_to_cake_env_env_7) } ∧
        scheme_to_cake_env_env_7 =
            { scheme_to_cake_env_env_6 with
              v := «namespace».nsBind (implode (lit "car")) car_v (sem_env.v scheme_to_cake_env_env_6) } ∧
          scheme_to_cake_env_env_6 =
              { scheme_to_cake_env_env_5 with
                v := «namespace».nsBind (implode (lit "cons")) cons_v (sem_env.v scheme_to_cake_env_env_5) } ∧
            scheme_to_cake_env_env_5 =
                { scheme_to_cake_env_env_4 with
                  v := «namespace».nsBind (implode (lit "seqv")) seqv_v (sem_env.v scheme_to_cake_env_env_4) } ∧
              scheme_to_cake_env_env_4 =
                  { scheme_to_cake_env_env_3 with
                    v := «namespace».nsBind (implode (lit "sminus")) sminus_v (sem_env.v scheme_to_cake_env_env_3) } ∧
                scheme_to_cake_env_env_3 =
                    { scheme_to_cake_env_env_2 with
                      v := «namespace».nsBind (implode (lit "smul")) smul_v (sem_env.v scheme_to_cake_env_env_2) } ∧
                  scheme_to_cake_env_env_2 =
                      { scheme_to_cake_env_env_1 with
                        v := «namespace».nsBind (implode (lit "sadd")) sadd_v (sem_env.v scheme_to_cake_env_env_1) } ∧
                    scheme_to_cake_env_env_1 =
                        write_cons (implode (lit "Throw")) (1, TypeStamp (implode (lit "Throw")) 4 8)
                          (write_cons (implode (lit "Proc")) (1, TypeStamp (implode (lit "Proc")) 4 7)
                            (write_cons (implode (lit "Ex")) (1, TypeStamp (implode (lit "Ex")) 4 6)
                              (write_cons (implode (lit "Wrong")) (1, TypeStamp (implode (lit "Wrong")) 4 5)
                                (write_cons (implode (lit "PairP")) (1, TypeStamp (implode (lit "PairP")) 4 4)
                                  (write_cons (implode (lit "Null")) (0, TypeStamp (implode (lit "Null")) 4 3)
                                    (write_cons (implode (lit "Prim")) (1, TypeStamp (implode (lit "Prim")) 4 2)
                                      (write_cons (implode (lit "SBool")) (1, TypeStamp (implode (lit "SBool")) 4 1)
                                        (write_cons (implode (lit "SNum")) (1, TypeStamp (implode (lit "SNum")) 4 0)
                                          scheme_to_cake_env_env_0)))))))) ∧
                      scheme_to_cake_env_env_13 =
                          { scheme_to_cake_env_env_12 with
                            v :=
                              «namespace».nsBind (implode (lit "callcc")) callcc_v
                                («namespace».nsBind (implode (lit "app")) app_v (sem_env.v scheme_to_cake_env_env_12)) } ∧
                        scheme_to_cake_env_env_12 =
                            { scheme_to_cake_env_env_11 with
                              v :=
                                «namespace».nsBind (implode (lit "allocate_list")) allocate_list_v
                                  (sem_env.v scheme_to_cake_env_env_11) } ∧
                          scheme_to_cake_env_env_11 =
                              { scheme_to_cake_env_env_10 with
                                v :=
                                  «namespace».nsBind (implode (lit "throw")) throw_v
                                    (sem_env.v scheme_to_cake_env_env_10) } ∧
                            scheme_to_cake_env_env_10 =
                                { scheme_to_cake_env_env_9 with
                                  v :=
                                    «namespace».nsBind (implode (lit "ispair")) ispair_v
                                      (sem_env.v scheme_to_cake_env_env_9) } ∧
                              scheme_to_cake_env_env_0 =
                                write_cons (implode (lit "IsPair")) (0, TypeStamp (implode (lit "IsPair")) 3 9)
                                  (write_cons (implode (lit "IsNull")) (0, TypeStamp (implode (lit "IsNull")) 3 8)
                                    (write_cons (implode (lit "Cdr")) (0, TypeStamp (implode (lit "Cdr")) 3 7)
                                      (write_cons (implode (lit "Car")) (0, TypeStamp (implode (lit "Car")) 3 6)
                                        (write_cons (implode (lit "Cons")) (0, TypeStamp (implode (lit "Cons")) 3 5)
                                          (write_cons (implode (lit "CallCC")) (0, TypeStamp (implode (lit "CallCC")) 3 4)
                                            (write_cons (implode (lit "SEqv")) (0, TypeStamp (implode (lit "SEqv")) 3 3)
                                              (write_cons (implode (lit "SMinus"))
                                                (0, TypeStamp (implode (lit "SMinus")) 3 2)
                                                (write_cons (implode (lit "SMul"))
                                                  (0, TypeStamp (implode (lit "SMul")) 3 1)
                                                  (write_cons (implode (lit "SAdd"))
                                                    (0, TypeStamp (implode (lit "SAdd")) 3 0)
                                                    scheme_to_cake_env_env))))))))) := by
  repeat' constructor

/- HOL4: scheme_to_cake_env_env =
  write_cons «Some» (1,TypeStamp «Some» 2 1) (write_cons «None» (0,TypeStamp «None» 2 0) empty_env) ∧
  scheme_to_cake_env_env_9 = scheme_to_cake_env_env_8 with v := nsBind «isnull» isnull_v scheme_to_cake_env_env_8.v ∧
  scheme_to_cake_env_env_8 = scheme_to_cake_env_env_7 with v := nsBind «cdr» cdr_v scheme_to_cake_env_env_7.v ∧
  scheme_to_cake_env_env_7 = scheme_to_cake_env_env_6 with v := nsBind «car» car_v scheme_to_cake_env_env_6.v ∧
  scheme_to_cake_env_env_6 = scheme_to_cake_env_env_5 with v := nsBind «cons» cons_v scheme_to_cake_env_env_5.v ∧
  scheme_to_cake_env_env_5 = scheme_to_cake_env_env_4 with v := nsBind «seqv» seqv_v scheme_to_cake_env_env_4.v ∧
  scheme_to_cake_env_env_4 = scheme_to_cake_env_env_3 with v := nsBind «sminus» sminus_v scheme_to_cake_env_env_3.v ∧
  scheme_to_cake_env_env_3 = scheme_to_cake_env_env_2 with v := nsBind «smul» smul_v scheme_to_cake_env_env_2.v ∧
  scheme_to_cake_env_env_2 = scheme_to_cake_env_env_1 with v := nsBind «sadd» sadd_v scheme_to_cake_env_env_1.v ∧
  scheme_to_cake_env_env_1 =
  write_cons «Throw» (1,TypeStamp «Throw» 4 8)
    (write_cons «Proc» (1,TypeStamp «Proc» 4 7)
       (write_cons «Ex» (1,TypeStamp «Ex» 4 6)
          (write_cons «Wrong» (1,TypeStamp «Wrong» 4 5)
             (write_cons «PairP» (1,TypeStamp «PairP» 4 4)
                (write_cons «Null» (0,TypeStamp «Null» 4 3)
                   (write_cons «Prim» (1,TypeStamp «Prim» 4 2)
                      (write_cons «SBool» (1,TypeStamp «SBool» 4 1)
                         (write_cons «SNum» (1,TypeStamp «SNum» 4 0) scheme_to_cake_env_env_0)))))))) ∧
  scheme_to_cake_env_env_13 =
  scheme_to_cake_env_env_12 with v := nsBind «callcc» callcc_v (nsBind «app» app_v scheme_to_cake_env_env_12.v) ∧
  scheme_to_cake_env_env_12 =
  scheme_to_cake_env_env_11 with v := nsBind «allocate_list» allocate_list_v scheme_to_cake_env_env_11.v ∧
  scheme_to_cake_env_env_11 = scheme_to_cake_env_env_10 with v := nsBind «throw» throw_v scheme_to_cake_env_env_10.v ∧
  scheme_to_cake_env_env_10 = scheme_to_cake_env_env_9 with v := nsBind «ispair» ispair_v scheme_to_cake_env_env_9.v ∧
  scheme_to_cake_env_env_0 =
  write_cons «IsPair» (0,TypeStamp «IsPair» 3 9)
    (write_cons «IsNull» (0,TypeStamp «IsNull» 3 8)
       (write_cons «Cdr» (0,TypeStamp «Cdr» 3 7)
          (write_cons «Car» (0,TypeStamp «Car» 3 6)
             (write_cons «Cons» (0,TypeStamp «Cons» 3 5)
                (write_cons «CallCC» (0,TypeStamp «CallCC» 3 4)
                   (write_cons «SEqv» (0,TypeStamp «SEqv» 3 3)
                      (write_cons «SMinus» (0,TypeStamp «SMinus» 3 2)
                         (write_cons «SMul» (0,TypeStamp «SMul» 3 1)
                            (write_cons «SAdd» (0,TypeStamp «SAdd» 3 0) scheme_to_cake_env_env))))))))) -/
theorem scheme_init_env_defs :
    scheme_to_cake_env_env =
        write_cons (implode (lit "Some")) (1, TypeStamp (implode (lit "Some")) 2 1)
          (write_cons (implode (lit "None")) (0, TypeStamp (implode (lit "None")) 2 0) empty_env) ∧
      scheme_to_cake_env_env_9 =
          { scheme_to_cake_env_env_8 with
            v := «namespace».nsBind (implode (lit "isnull")) isnull_v (sem_env.v scheme_to_cake_env_env_8) } ∧
        scheme_to_cake_env_env_8 =
            { scheme_to_cake_env_env_7 with
              v := «namespace».nsBind (implode (lit "cdr")) cdr_v (sem_env.v scheme_to_cake_env_env_7) } ∧
          scheme_to_cake_env_env_7 =
              { scheme_to_cake_env_env_6 with
                v := «namespace».nsBind (implode (lit "car")) car_v (sem_env.v scheme_to_cake_env_env_6) } ∧
            scheme_to_cake_env_env_6 =
                { scheme_to_cake_env_env_5 with
                  v := «namespace».nsBind (implode (lit "cons")) cons_v (sem_env.v scheme_to_cake_env_env_5) } ∧
              scheme_to_cake_env_env_5 =
                  { scheme_to_cake_env_env_4 with
                    v := «namespace».nsBind (implode (lit "seqv")) seqv_v (sem_env.v scheme_to_cake_env_env_4) } ∧
                scheme_to_cake_env_env_4 =
                    { scheme_to_cake_env_env_3 with
                      v := «namespace».nsBind (implode (lit "sminus")) sminus_v (sem_env.v scheme_to_cake_env_env_3) } ∧
                  scheme_to_cake_env_env_3 =
                      { scheme_to_cake_env_env_2 with
                        v := «namespace».nsBind (implode (lit "smul")) smul_v (sem_env.v scheme_to_cake_env_env_2) } ∧
                    scheme_to_cake_env_env_2 =
                        { scheme_to_cake_env_env_1 with
                          v := «namespace».nsBind (implode (lit "sadd")) sadd_v (sem_env.v scheme_to_cake_env_env_1) } ∧
                      scheme_to_cake_env_env_1 =
                          write_cons (implode (lit "Throw")) (1, TypeStamp (implode (lit "Throw")) 4 8)
                            (write_cons (implode (lit "Proc")) (1, TypeStamp (implode (lit "Proc")) 4 7)
                              (write_cons (implode (lit "Ex")) (1, TypeStamp (implode (lit "Ex")) 4 6)
                                (write_cons (implode (lit "Wrong")) (1, TypeStamp (implode (lit "Wrong")) 4 5)
                                  (write_cons (implode (lit "PairP")) (1, TypeStamp (implode (lit "PairP")) 4 4)
                                    (write_cons (implode (lit "Null")) (0, TypeStamp (implode (lit "Null")) 4 3)
                                      (write_cons (implode (lit "Prim")) (1, TypeStamp (implode (lit "Prim")) 4 2)
                                        (write_cons (implode (lit "SBool")) (1, TypeStamp (implode (lit "SBool")) 4 1)
                                          (write_cons (implode (lit "SNum")) (1, TypeStamp (implode (lit "SNum")) 4 0)
                                            scheme_to_cake_env_env_0)))))))) ∧
                        scheme_to_cake_env_env_13 =
                            { scheme_to_cake_env_env_12 with
                              v :=
                                «namespace».nsBind (implode (lit "callcc")) callcc_v
                                  («namespace».nsBind (implode (lit "app")) app_v
                                    (sem_env.v scheme_to_cake_env_env_12)) } ∧
                          scheme_to_cake_env_env_12 =
                              { scheme_to_cake_env_env_11 with
                                v :=
                                  «namespace».nsBind (implode (lit "allocate_list")) allocate_list_v
                                    (sem_env.v scheme_to_cake_env_env_11) } ∧
                            scheme_to_cake_env_env_11 =
                                { scheme_to_cake_env_env_10 with
                                  v :=
                                    «namespace».nsBind (implode (lit "throw")) throw_v
                                      (sem_env.v scheme_to_cake_env_env_10) } ∧
                              scheme_to_cake_env_env_10 =
                                  { scheme_to_cake_env_env_9 with
                                    v :=
                                      «namespace».nsBind (implode (lit "ispair")) ispair_v
                                        (sem_env.v scheme_to_cake_env_env_9) } ∧
                                scheme_to_cake_env_env_0 =
                                  write_cons (implode (lit "IsPair")) (0, TypeStamp (implode (lit "IsPair")) 3 9)
                                    (write_cons (implode (lit "IsNull")) (0, TypeStamp (implode (lit "IsNull")) 3 8)
                                      (write_cons (implode (lit "Cdr")) (0, TypeStamp (implode (lit "Cdr")) 3 7)
                                        (write_cons (implode (lit "Car")) (0, TypeStamp (implode (lit "Car")) 3 6)
                                          (write_cons (implode (lit "Cons")) (0, TypeStamp (implode (lit "Cons")) 3 5)
                                            (write_cons (implode (lit "CallCC"))
                                              (0, TypeStamp (implode (lit "CallCC")) 3 4)
                                              (write_cons (implode (lit "SEqv")) (0, TypeStamp (implode (lit "SEqv")) 3 3)
                                                (write_cons (implode (lit "SMinus"))
                                                  (0, TypeStamp (implode (lit "SMinus")) 3 2)
                                                  (write_cons (implode (lit "SMul"))
                                                    (0, TypeStamp (implode (lit "SMul")) 3 1)
                                                    (write_cons (implode (lit "SAdd"))
                                                      (0, TypeStamp (implode (lit "SAdd")) 3 0)
                                                      scheme_to_cake_env_env))))))))) := by
  repeat' constructor

/- HOL4: (∀ffi po.
     scheme_to_cake_env_st (ffi,po) =
     <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 3; next_exn_stamp := 4; eval_state := NONE;
       ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|>) ∧
  (∀ffi po.
     scheme_to_cake_env_st_1 (ffi,po) =
     <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 5; next_exn_stamp := 4; eval_state := NONE;
       ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|>) ∧
  ∀ffi po.
    scheme_to_cake_env_st_0 (ffi,po) =
    <|clock := 0; refs := []; ffi := ffi; next_type_stamp := 4; next_exn_stamp := 4; eval_state := NONE;
      ptr_eq_oracle := po; eval_oracle := K (F,K (K (K 0)))|> -/
theorem scheme_init_st_defs {α : Type} [Nonempty α] :
    (∀ (ffi : ffi_state α) (po : Nat → Nat → Prop),
        scheme_to_cake_env_st (ffi, po) =
          {
            clock := 0, refs := [], ffi := ffi, next_type_stamp := 3, next_exn_stamp := 4, eval_state := none,
            ptr_eq_oracle := po, eval_oracle := K (False, K (K (K 0))) : state α }) ∧
      (∀ (ffi : ffi_state α) (po : Nat → Nat → Prop),
          scheme_to_cake_env_st_1 (ffi, po) =
            {
              clock := 0, refs := [], ffi := ffi, next_type_stamp := 5, next_exn_stamp := 4, eval_state := none,
              ptr_eq_oracle := po, eval_oracle := K (False, K (K (K 0))) : state α }) ∧
        ∀ (ffi : ffi_state α) (po : Nat → Nat → Prop),
          scheme_to_cake_env_st_0 (ffi, po) =
            {
              clock := 0, refs := [], ffi := ffi, next_type_stamp := 4, next_exn_stamp := 4, eval_state := none,
              ptr_eq_oracle := po, eval_oracle := K (False, K (K (K 0))) : state α } := by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/- HOL4: nsLookup scheme_to_cake_env_env.c (Short «SNum») = nsLookup empty_env.c (Short «SNum») -/
theorem «example» :
    «namespace».nsLookup (sem_env.c scheme_to_cake_env_env) («namespace».Short (implode (lit "SNum"))) =
      «namespace».nsLookup (sem_env.c empty_env) («namespace».Short (implode (lit "SNum"))) := by
  simp +decide [scheme_to_cake_env_env, ml_prog.write_cons, ml_prog.empty_env, «namespace».nsAppend, «namespace».nsSing,
    «namespace».nsEmpty, «namespace».nsLookup, ALOOKUP]

/- HOL4: nsLookup scheme_to_cake_env.c (Short «SNum») =
  case nsLookup scheme_to_cake_env_env_1.c (Short «SNum») of
    NONE => nsLookup init_env.c (Short «SNum»)
  | SOME x => SOME x -/
theorem example1 :
    «namespace».nsLookup (sem_env.c scheme_to_cake_env) («namespace».Short (implode (lit "SNum"))) =
      match «namespace».nsLookup (sem_env.c scheme_to_cake_env_env_1) («namespace».Short (implode (lit "SNum"))) with
      | none => «namespace».nsLookup (sem_env.c init_env) («namespace».Short (implode (lit "SNum")))
      | some x => some x := by
  have h1 : sem_env.c scheme_to_cake_env = «namespace».nsAppend (sem_env.c scheme_to_cake_env_env_1) (sem_env.c init_env) := rfl
  rw [h1]
  simp +decide [scheme_to_cake_env_env_1, scheme_to_cake_env_env_0, scheme_to_cake_env_env, ml_prog.write_cons, ml_prog.empty_env,
    ml_prog.init_env, «namespace».nsAppend, «namespace».nsSing, «namespace».nsEmpty, «namespace».nsLookup, ALOOKUP]

end scheme_to_cake_env
