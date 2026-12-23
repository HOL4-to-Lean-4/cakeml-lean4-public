import CakeML.Compiler.Backend.SourceLiftConsts
import CakeML.Semantics.Ast
import CakeML.Basis.Pure.Mlstring
import CakeML.Semantics.Proofs.EvaluateProps
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.Proofs.NamespaceProps
import CakeML.Semantics.Proofs.SemanticPrimitivesProps
import CakeML.Compiler.Backend.Semantics.EvalSem
import CakeML.Compiler.Backend.Semantics.EvalSemProps
import CakeML.Compiler.Backend.Proofs.SourceAdjustDecsProof

noncomputable section
open Classical
namespace Aux.M8PartA
theorem update_domain {α β : Type} (fm : HOL.fmap α β) (a : α) (b : β) :
    HOL.SUBSET (HOL.FDOM fm) (HOL.FDOM (HOL.FUPDATE fm (a,b))) := by
  intro x hx
  by_cases h : x = a <;> simp_all [HOL.FDOM, HOL.FUPDATE]
theorem fmap_ext {α β : Type} {a b : HOL.fmap α β}
    (h : ∀ x, HOL.FLOOKUP a x = HOL.FLOOKUP b x) : a = b := by
  cases a with
  | mk al af =>
      cases b with
      | mk bl bf =>
          have he : al = bl := funext h
          cases he
          rfl
theorem optrel_mono {α β : Type} {R S : α → β → Prop}
    (h : ∀ x y, R x y → S x y) {a : Option α} {b : Option β}
    (hr : HOL.OPTREL R a b) : HOL.OPTREL S a b := by
  cases a <;> cases b <;> simp_all [HOL.OPTREL]
end Aux.M8PartA
namespace source_lift_constsProof
open HOL ast «namespace» mlstring semanticPrimitivesProps evalSem source_lift_consts source_adjust_decsProof

open semanticPrimitives hiding state declare_env
set_option linter.unusedVariables false
abbrev EnvV := sem_env v
abbrev VR := v → v → Prop
abbrev DR := Option eval_state → Option eval_state → Prop
abbrev CEnv := «namespace» modN conN (Nat × stamp)
/- HOL4: Inductive constant_exp:
  (∀l. constant_exp (Lit l)) ∧
  (∀x e. constant_exp (Fun x e)) ∧
  (∀cn es. EVERY constant_exp es ⇒ constant_exp (Con cn es)) ∧
  (∀e ty. constant_exp e ⇒ constant_exp (Tannot e ty)) ∧
  (∀e loc. constant_exp e ⇒ constant_exp (Lannot e loc))
End -/
def constant_exp (e : exp) :=
  ∀ P : exp → Prop, (∀ l, P (Lit l)) → (∀ x b, P (Fun x b)) →
  (∀ c es, EVERY P es → P (Con c es)) → (∀ x t, P x → P (Tannot x t)) →
  (∀ x l, P x → P (Lannot x l)) → P e
/- HOL4: Definition lift_env_rel_def:
  lift_env_rel R (fvs:mlstring |-> unit) ren (env:v sem_env) env' ⇔
    env.c = env'.c ∧
    (∀m x. OPTREL R (nsLookup env.v (Long m x))
                   (nsLookup env'.v (Long m x))) ∧
    (∀x. x ∈ FDOM fvs ⇒
      OPTREL R (nsLookup env.v (Short x))
               (nsLookup env'.v (rename_var ren (Short x))))
End -/
def lift_env_rel {α : Type} (R : v → α → Prop) (f : Names) (r : Ren) (s : EnvV) (t : sem_env α) :=
  s.c = t.c ∧
  (∀ m x, OPTREL R (nsLookup s.v (Long m x)) (nsLookup t.v (Long m x))) ∧
  ∀ x, FDOM f x → OPTREL R (nsLookup s.v (Short x)) (nsLookup t.v (rename_var r (Short x)))
/- HOL4: Inductive value_ready:
  (∀env l. value_ready env (Lit l)) ∧
  (∀env x e. value_ready env (Fun x e)) ∧
  (∀env id v. nsLookup env.v id = SOME v ⇒ value_ready env (Var id)) ∧
  (∀env cn es.
    do_con_check env.c cn (LENGTH es) ∧ EVERY (value_ready env) es ⇒
    value_ready env (Con cn es)) ∧
  (∀env e ty. value_ready env e ⇒ value_ready env (Tannot e ty)) ∧
  (∀env e loc. value_ready env e ⇒ value_ready env (Lannot e loc))
End -/
def value_ready {α : Type} (s : sem_env α) (e : exp) :=
  ∀ P : exp → Prop, (∀ l, P (Lit l)) → (∀ x b, P (Fun x b)) →
    (∀ i a, nsLookup s.v i = some a → P (Ident i)) →
    (∀ c es, do_con_check s.c c (LENGTH es) ∧ EVERY P es → P (Con c es)) →
    (∀ x t, P x → P (Tannot x t)) → (∀ x l, P x → P (Lannot x l)) → P e
/- HOL4: Definition lift_state_extends_def:
  lift_state_extends (n:num,ds:dec list,used:mlstring |-> unit) (n1,ds1,used1) ⇔
    n ≤ n1 ∧ FDOM used ⊆ FDOM used1 ∧ ∃extra. ds1 = extra ++ ds
End -/
def lift_state_extends {α : Type} (s : St) (t : Nat × List dec × fmap varN α) :=
  s.1 ≤ t.1 ∧ SUBSET (FDOM s.2.2) (FDOM t.2.2) ∧ ∃ ds, t.2.1 = ds ++ s.2.1
/- HOL4: Inductive tree_constructors:
  (∀c e fvs value children.
    check_exp_constructors c e ∧ EVERY (tree_constructors c) children ∧
    (∀cn es. e = Con cn es ⇒ do_con_check c cn (LENGTH children)) ⇒
    tree_constructors c (Lift e fvs value children))
End -/
def tree_constructors (c : CEnv) (t : lift_tree) :=
  ∀ P : lift_tree → Prop, (∀ e f b xs, check_exp_constructors c e ∧ EVERY P xs ∧
    (∀ cn es, e = Con cn es → do_con_check c cn xs.length) → P (Lift e f b xs)) → P t
/- HOL4: Inductive lift_value_rel:
  (∀C E l. lift_value_rel C E (Litv l) (Litv l)) ∧
  (∀C E b loc. lift_value_rel C E (Loc b loc) (Loc b loc)) ∧
  (∀C E stamp xs ys.
    LIST_REL (lift_value_rel C E) xs ys ⇒
    lift_value_rel C E (Conv stamp xs) (Conv stamp ys)) ∧
  (∀C E xs ys.
    LIST_REL (lift_value_rel C E) xs ys ⇒
    lift_value_rel C E (Vectorv xs) (Vectorv ys)) ∧
  (∀C E env x e env' x' e'.
    C (Closure env x e) (Closure env' x' e') ⇒
    lift_value_rel C E (Closure env x e) (Closure env' x' e')) ∧
  (∀C E env funs f env' funs' f'.
    C (Recclosure env funs f) (Recclosure env' funs' f') ⇒
    lift_value_rel C E (Recclosure env funs f) (Recclosure env' funs' f')) ∧
  (∀C E env env' id.
    E env env' ⇒ lift_value_rel C E (Env env id) (Env env' id))
End -/
def lift_value_rel (C : VR) (E : EnvV → EnvV → Prop) (a b : v) :=
  ∀ R : VR, (∀ l, R (Litv l) (Litv l)) → (∀ p i, R (Loc p i) (Loc p i)) →
  (∀ c xs ys, LIST_REL R xs ys → R (Conv c xs) (Conv c ys)) →
  (∀ xs ys, LIST_REL R xs ys → R (Vectorv xs) (Vectorv ys)) →
  (∀ s x e t y d, C (Closure s x e) (Closure t y d) → R (Closure s x e) (Closure t y d)) →
  (∀ s fs x t gs y, C (Recclosure s fs x) (Recclosure t gs y) → R (Recclosure s fs x) (Recclosure t gs y)) →
  (∀ s t i, E s t → R (Env s i) (Env t i)) → R a b
/- HOL4: Definition exp_names_def:
  exp_names (Raise e) = exp_names e ∧
  exp_names (Handle e pes) = exp_names e ∪ exp_names_pes pes ∧
  exp_names (Lit l) = {} ∧
  exp_names (Con cn es) = exp_names_exps es ∧
  exp_names (Var (Short x)) = {x} ∧
  exp_names (Var (Long mn x)) = {} ∧
  exp_names (Fun x e) = x INSERT exp_names e ∧
  exp_names (App op es) = exp_names_exps es ∧
  exp_names (Log op e1 e2) = exp_names e1 ∪ exp_names e2 ∧
  exp_names (If e1 e2 e3) = exp_names e1 ∪ exp_names e2 ∪ exp_names e3 ∧
  exp_names (Mat e pes) = exp_names e ∪ exp_names_pes pes ∧
  exp_names (Let NONE e1 e2) = exp_names e1 ∪ exp_names e2 ∧
  exp_names (Let (SOME x) e1 e2) = x INSERT (exp_names e1 ∪ exp_names e2) ∧
  exp_names (Letrec funs e) = exp_names_funs funs ∪ exp_names e ∧
  exp_names (Tannot e ty) = exp_names e ∧
  exp_names (Lannot e loc) = exp_names e ∧
  exp_names (Open path e) = exp_names e ∧
  exp_names (Assert e sa) = exp_names e ∧
  exp_names_exps [] = {} ∧
  exp_names_exps (e::es) = exp_names e ∪ exp_names_exps es ∧
  exp_names_pes [] = {} ∧
  exp_names_pes ((p,e)::pes) =
    set (pat_bindings p) ∪ exp_names e ∪ exp_names_pes pes ∧
  exp_names_funs [] = {} ∧
  exp_names_funs ((f,x,e)::funs) =
    f INSERT (x INSERT (exp_names e ∪ exp_names_funs funs)) -/
mutual
def exp_names : exp → set varN
  | Raise e | Tannot e _ | Lannot e _ | Open _ e | Assert e _ => exp_names e
  | Handle e ps | Mat e ps => UNION (exp_names e) (exp_names_pes ps)
  | Lit _ | Ident (Long _ _) => EMPTY
  | Con _ es | App _ es => exp_names_exps es
  | Ident (Short x) => INSERT x EMPTY
  | Fun n e => INSERT n (exp_names e)
  | Log _ x y | Let none x y => UNION (exp_names x) (exp_names y)
  | Let (some n) x y => INSERT n (UNION (exp_names x) (exp_names y))
  | If x y z => UNION (UNION (exp_names x) (exp_names y)) (exp_names z)
  | Letrec fs e => UNION (exp_names_funs fs) (exp_names e)
def exp_names_exps : List exp → set varN
  | [] => EMPTY
  | e::es => UNION (exp_names e) (exp_names_exps es)
def exp_names_pes : Rows → set varN
  | [] => EMPTY
  | (p,e)::ps => UNION (UNION (LIST_TO_SET (pat_bindings p)) (exp_names e)) (exp_names_pes ps)
def exp_names_funs : Funs → set varN
  | [] => EMPTY
  | (f,x,e)::fs => INSERT f (INSERT x (UNION (exp_names e) (exp_names_funs fs)))
end
/- HOL4: Definition lift_match_rel_def:
  (lift_match_rel R (Match bs) (Match bs') ⇔
    LIST_REL (λa b. FST a = FST b ∧ R (SND a) (SND b)) bs bs') ∧
  (lift_match_rel R No_match No_match ⇔ T) ∧
  (lift_match_rel R Match_type_error Match_type_error ⇔ T) ∧
  (lift_match_rel R _ _ ⇔ F)
End -/
def lift_match_rel {α β γ : Type} (R : α → β → Prop) :
    match_result (List (γ × α)) → match_result (List (γ × β)) → Prop
  | Match a,Match b => LIST_REL (fun x y => x.1 = y.1 ∧ R x.2 y.2) a b
  | No_match,No_match | Match_type_error,Match_type_error => True
  | _,_ => False
/- HOL4: Definition exp_free_names_def:
  exp_free_names (Raise e) = exp_free_names e ∧
  exp_free_names (Handle e pes) = exp_free_names e ∪ exp_free_names_pes pes ∧
  exp_free_names (Lit l) = {} ∧
  exp_free_names (Con cn es) = exp_free_names_exps es ∧
  exp_free_names (Var (Short x)) = {x} ∧
  exp_free_names (Var (Long mn x)) = {} ∧
  exp_free_names (Fun x e) = exp_free_names e DELETE x ∧
  exp_free_names (App op es) = exp_free_names_exps es ∧
  exp_free_names (Log op e1 e2) = exp_free_names e1 ∪ exp_free_names e2 ∧
  exp_free_names (If e1 e2 e3) =
    exp_free_names e1 ∪ exp_free_names e2 ∪ exp_free_names e3 ∧
  exp_free_names (Mat e pes) = exp_free_names e ∪ exp_free_names_pes pes ∧
  exp_free_names (Let NONE e1 e2) = exp_free_names e1 ∪ exp_free_names e2 ∧
  exp_free_names (Let (SOME x) e1 e2) =
    exp_free_names e1 ∪ (exp_free_names e2 DELETE x) ∧
  exp_free_names (Letrec funs e) =
    (exp_free_names_funs funs ∪ exp_free_names e) DIFF set (MAP FST funs) ∧
  exp_free_names (Tannot e ty) = exp_free_names e ∧
  exp_free_names (Lannot e loc) = exp_free_names e ∧
  exp_free_names (Open path e) = exp_free_names e ∧
  exp_free_names (Assert e sa) = exp_free_names e ∧
  exp_free_names_exps [] = {} ∧
  exp_free_names_exps (e::es) = exp_free_names e ∪ exp_free_names_exps es ∧
  exp_free_names_pes [] = {} ∧
  exp_free_names_pes ((p,e)::pes) =
    (exp_free_names e DIFF set (pat_bindings p)) ∪ exp_free_names_pes pes ∧
  exp_free_names_funs [] = {} ∧
  exp_free_names_funs ((f,x,e)::funs) =
    (exp_free_names e DELETE x) ∪ exp_free_names_funs funs -/
mutual
def exp_free_names : exp → set varN
  | Raise e | Tannot e _ | Lannot e _ | Open _ e | Assert e _ => exp_free_names e
  | Handle e ps | Mat e ps => UNION (exp_free_names e) (exp_free_names_pes ps)
  | Lit _ | Ident (Long _ _) => EMPTY
  | Con _ es | App _ es => exp_free_names_exps es
  | Ident (Short x) => INSERT x EMPTY
  | Fun n e => DELETE (exp_free_names e) n
  | Log _ x y | Let none x y => UNION (exp_free_names x) (exp_free_names y)
  | Let (some n) x y => UNION (exp_free_names x) (DELETE (exp_free_names y) n)
  | If x y z => UNION (UNION (exp_free_names x) (exp_free_names y)) (exp_free_names z)
  | Letrec fs e => DIFF (UNION (exp_free_names_funs fs) (exp_free_names e)) (LIST_TO_SET (fs.map Prod.fst))
def exp_free_names_exps : List exp → set varN
  | [] => EMPTY
  | e::es => UNION (exp_free_names e) (exp_free_names_exps es)
def exp_free_names_pes : Rows → set varN
  | [] => EMPTY
  | (p,e)::ps => UNION (DIFF (exp_free_names e) (LIST_TO_SET (pat_bindings p))) (exp_free_names_pes ps)
def exp_free_names_funs : Funs → set varN
  | [] => EMPTY
  | (f,x,e)::fs => UNION (DELETE (exp_free_names e) x) (exp_free_names_funs fs)
end
/- HOL4: Definition lift_state_fresh_def:
  lift_state_fresh (n:num,ds:dec list,used:mlstring |-> unit) ⇔
    ∀k. n ≤ k ⇒ FLOOKUP used (make_name k) = NONE
End -/
def lift_state_fresh (s : St) := ∀ k, s.1 ≤ k → FLOOKUP s.2.2 (make_name k) = none
/- HOL4: Inductive tree_names_bounded:
  (∀limit e fvs value children.
    (∀x. x ∈ exp_names e ⇒ bump x 0 ≤ limit) ∧
    EVERY (tree_names_bounded limit) children ⇒
    tree_names_bounded limit (Lift e fvs value children))
End -/
def tree_names_bounded (n : Nat) (t : lift_tree) :=
  ∀ P : lift_tree → Prop, (∀ e f b xs, (∀ x, exp_names e x → bump x 0 ≤ n) ∧
    EVERY P xs → P (Lift e f b xs)) → P t
/- HOL4: Definition lift_function_body_def:
  lift_function_body bound ren st x body =
    if is_Fun (tree_exp body) then
      lower_exp LiftValues (bound |+ (x,())) (fdomsub ren x) st body
    else
      lift_exp LiftValues (bound |+ (x,())) (fdomsub ren x) st body
End -/
def lift_function_body (b : Names) (r : Ren) (s : St) (x : varN) (a : lift_tree) :=
  if is_Fun (tree_exp a) then lower_exp LiftValues (FUPDATE b (x,())) (fdomsub r x) s a
  else lift_exp LiftValues (FUPDATE b (x,())) (fdomsub r x) s a
/- HOL4: Definition lift_decs_env_def:
  (lift_decs_env (s:'ffi evalSem$state) [] env target ⇔
    target = env) ∧
  (lift_decs_env s (d::ds) env target ⇔
    ∃delta.
      evaluate_decs s env [d] = (s,Rval delta) ∧
      lift_decs_env s ds (extend_dec_env delta env) target)
End -/
def lift_decs_env {φ : Type} (s : state φ) : List dec → EnvV → EnvV → Prop
  | [],e,t => t = e
  | d::ds,e,t => ∃ a, evaluate_decs s e [d] = (s,Rval a) ∧ lift_decs_env s ds (extend_dec_env a e) t
/- HOL4: Definition lift_state_rel_def:
  lift_state_rel R D (s:'ffi evalSem$state) s' ⇔
    s.clock = s'.clock ∧ s.ffi = s'.ffi ∧
    s.ptr_eq_oracle = s'.ptr_eq_oracle ∧
    s.next_type_stamp = s'.next_type_stamp ∧
    s.next_exn_stamp = s'.next_exn_stamp ∧
    D s.eval_state s'.eval_state ∧
    LIST_REL (sv_rel R) s.refs s'.refs
End -/
def lift_state_rel {φ : Type} (R : VR) (D : DR) (s t : state φ) :=
  s.clock = t.clock ∧ s.ffi = t.ffi ∧ s.ptr_eq_oracle = t.ptr_eq_oracle ∧
  s.next_type_stamp = t.next_type_stamp ∧ s.next_exn_stamp = t.next_exn_stamp ∧
  D s.eval_state t.eval_state ∧ LIST_REL (sv_rel R) s.refs t.refs
/- HOL4: Definition lift_result_rel_def:
  (lift_result_rel success_rel R (Rval x) (Rval y) ⇔ success_rel x y) ∧
  (lift_result_rel success_rel R (Rerr (Rraise x)) (Rerr (Rraise y)) ⇔ R x y) ∧
  (lift_result_rel success_rel R (Rerr (Rabort a)) (Rerr (Rabort b)) ⇔ a = b) ∧
  (lift_result_rel success_rel R _ _ ⇔ F)
End -/
def lift_result_rel {α β γ δ : Type} (f : α → β → Prop) (R : γ → δ → Prop) : result α γ → result β δ → Prop
  | Rval x,Rval y => f x y
  | Rerr (Rraise x),Rerr (Rraise y) => R x y
  | Rerr (Rabort x),Rerr (Rabort y) => x = y
  | _,_ => False
/- HOL4: Definition lift_eval_result_rel_def:
  lift_eval_result_rel R D success_rel (s,r) (s',r') ⇔
    lift_state_rel R D s s' ∧ lift_result_rel success_rel R r r'
End -/
def lift_eval_result_rel {φ α β : Type} (R : VR) (D : DR) (f : α → β → Prop)
    (a : state φ × result α v) (b : state φ × result β v) :=
  lift_state_rel R D a.1 b.1 ∧ lift_result_rel f R a.2 b.2
/- HOL4: Definition lift_thunk_result_rel_def:
  (lift_thunk_result_rel R BadRef BadRef ⇔ T) ∧
  (lift_thunk_result_rel R NotThunk NotThunk ⇔ T) ∧
  (lift_thunk_result_rel R (IsThunk mode value) (IsThunk mode' value') ⇔
    mode = mode' ∧ R value value') ∧
  (lift_thunk_result_rel R _ _ ⇔ F)
End -/
def lift_thunk_result_rel (R : VR) : dest_thunk_ret → dest_thunk_ret → Prop
  | BadRef,BadRef | NotThunk,NotThunk => True
  | IsThunk m x,IsThunk n y => m = n ∧ R x y
  | _,_ => False
/- HOL4: Inductive lift_pure_value:
  (∀env lit. lift_pure_value env (Lit lit) (Litv lit)) ∧
  (∀env x e. lift_pure_value env (Fun x e) (Closure env x e)) ∧
  (∀env id v. nsLookup env.v id = SOME v ⇒ lift_pure_value env (Var id) v) ∧
  (∀env cn es vs v.
    LIST_REL (lift_pure_value env) es vs ∧
    do_con_check env.c cn (LENGTH es) ∧ build_conv env.c cn vs = SOME v ⇒
    lift_pure_value env (Con cn es) v) ∧
  (∀env e v ty. lift_pure_value env e v ⇒ lift_pure_value env (Tannot e ty) v) ∧
  (∀env e v loc. lift_pure_value env e v ⇒ lift_pure_value env (Lannot e loc) v)
End -/
def lift_pure_value (s : EnvV) (e : exp) (a : v) :=
  ∀ P : exp → v → Prop, (∀ l, P (Lit l) (Litv l)) →
    (∀ x b, P (Fun x b) (Closure s x b)) →
    (∀ i u, nsLookup s.v i = some u → P (Ident i) u) →
    (∀ c es vs u, LIST_REL P es vs ∧ do_con_check s.c c (LENGTH es) ∧
      build_conv s.c c vs = some u → P (Con c es) u) →
    (∀ x u t, P x u → P (Tannot x t) u) → (∀ x u l, P x u → P (Lannot x l) u) → P e a
/- HOL4: Inductive lift_global_decs:
  (∀env. lift_global_decs [] env env) ∧
  (∀env name e v ds target.
    lift_pure_value env e v ∧ check_exp_constructors env.c e ∧
    lift_global_decs ds (env with v := nsBind name v env.v) target ⇒
    lift_global_decs (Dlet NoLocs (Pvar name) e::ds) env target) ∧
  (∀env funs ds target.
    ALL_DISTINCT (MAP FST funs) ∧
    EVERY (λ(f,x,e). check_exp_constructors env.c e) funs ∧
    lift_global_decs ds (env with v := build_rec_env funs env env.v) target ⇒
    lift_global_decs (Dletrec NoLocs funs::ds) env target)
End -/
inductive lift_global_decs : List dec → EnvV → EnvV → Prop where
  | nil {s} : lift_global_decs [] s s
  | valDecl {s : EnvV} {n e a ds t} : lift_pure_value s e a → check_exp_constructors s.c e →
      lift_global_decs ds {s with v := nsBind n a s.v} t →
      lift_global_decs (Dlet NoLocs (Pvar n) e::ds) s t
  | recDecl {s : EnvV} {fs : Funs} {ds t} : ALL_DISTINCT (fs.map Prod.fst) →
      EVERY (fun z => check_exp_constructors s.c z.2.2) fs →
      lift_global_decs ds {s with v := build_rec_env fs s s.v} t →
      lift_global_decs (Dletrec NoLocs fs::ds) s t
/- HOL4: Definition lift_renaming_wf_def:
  lift_renaming_wf (ren:mlstring |-> mlstring) (used:mlstring |-> unit) ⇔
    (∀name renamed. FLOOKUP ren name = SOME renamed ⇒ renamed ∈ FDOM used) ∧
    (∀name other renamed.
      FLOOKUP ren name = SOME renamed ∧ FLOOKUP ren other = SOME renamed ⇒
      name = other)
End -/
def lift_renaming_wf (r : Ren) (u : Names) :=
  (∀ x y, FLOOKUP r x = some y → FDOM u y) ∧
  ∀ x z y, FLOOKUP r x = some y ∧ FLOOKUP r z = some y → x = z
/- HOL4: Definition lift_scope_def:
  lift_scope R captures (bound:mlstring |-> unit) ren
    (n:num,ds:dec list,used:mlstring |-> unit) source global locals ⇔
    lift_renaming_wf ren used ∧
    lift_env_rel R captures ren source
      (global with v := nsBindList locals global.v) ∧
    lift_env_rel R (DRESTRICT captures (COMPL (FDOM bound))) ren source global ∧
    (∀name local_value. MEM (name,local_value) locals ⇒
      name ∈ FDOM used ∨
      ∃original. original ∈ FDOM bound ∧
        rename_var ren (Short original) = (Short name:(mlstring,mlstring) id)) ∧
    (∀name renamed. name ∈ FDOM captures ∧ name ∈ FDOM bound ∧
      [HOL4 proof text removed]
      IS_SOME (ALOOKUP locals renamed)) ∧
    (∀name. name ∈ FDOM captures ∧ name ∉ FDOM bound ⇒
      ∃renamed. rename_var ren (Short name) = (Short renamed:(mlstring,mlstring) id) ∧
        renamed ∈ FDOM used) ∧
    (∀name k. name ∈ FDOM captures ∧ n ≤ k ⇒
      rename_var ren (Short name) ≠ (Short (make_name k):(mlstring,mlstring) id)) ∧
    (∀k. n ≤ k ⇒ ALOOKUP locals (make_name k) = NONE)
End -/
def lift_scope {α : Type} (R : v → α → Prop) (f b : Names) (r : Ren) (s : St)
    (a : EnvV) (g : sem_env α) (ls : List (varN × α)) :=
  lift_renaming_wf r s.2.2 ∧ lift_env_rel R f r a {g with v := nsBindList ls g.v} ∧
  lift_env_rel R (DRESTRICT f (COMPL (FDOM b))) r a g ∧
  (∀ x w, (x,w) ∈ ls → FDOM s.2.2 x ∨ ∃ z, FDOM b z ∧ rename_var r (Short z) = Short x) ∧
  (∀ x y, FDOM f x ∧ FDOM b x ∧ rename_var r (Short x) = Short y → IS_SOME (ALOOKUP ls y)) ∧
  (∀ x, FDOM f x ∧ ¬ FDOM b x → ∃ y, rename_var r (Short x) = Short y ∧ FDOM s.2.2 y) ∧
  (∀ x k, FDOM f x ∧ s.1 ≤ k → rename_var r (Short x) ≠ Short (make_name k)) ∧
  ∀ k, s.1 ≤ k → ALOOKUP ls (make_name k) = none
/- HOL4: Definition lift_function_certificate_def:
  lift_function_certificate R source x e target e' ⇔
  ∃body limit captures bound ren n ds used n1 ds1 used1 base initial final locals.
    annotate_exp [] e = (body,limit,captures) ∧
    source_dce$no_Open e ∧ check_exp_constructors source.c e ∧
    bump x 0 ≤ n ∧ limit ≤ n ∧ lift_state_fresh (n,ds,used) ∧
    lift_function_body bound ren (n,ds,used) x body = (e',n1,ds1,used1) ∧
    lift_global_decs (REVERSE ds) base initial ∧
    lift_global_decs (REVERSE ds1) base final ∧
    target.c = final.c ∧
    (∀id. (∀name. id = Short name ⇒ name ∈ (exp_free_names e' DELETE x)) ⇒
      nsLookup target.v id = nsLookup (nsBindList locals final.v) id) ∧
    check_exp_constructors target.c e' ∧
    lift_scope R (fdomsub captures x) bound ren (n,ds,used) source initial locals ∧
    (∀name renamed. FLOOKUP ren name = SOME renamed ∧ renamed ≠ name ⇒
      ∀original. original ∈ exp_names e ∨ original = x ⇒ renamed ≠ original)
End -/
def lift_function_certificate (R : VR) (s : EnvV) (x : varN) (e : exp) (t : EnvV) (d : exp) :=
  ∃ a k f b r n ds u m ys w base init last ls,
    annotate_exp [] e = (a,k,f) ∧ source_dce.no_Open e ∧ check_exp_constructors s.c e ∧
    bump x 0 ≤ n ∧ k ≤ n ∧ lift_state_fresh (n,ds,u) ∧
    lift_function_body b r (n,ds,u) x a = (d,m,ys,w) ∧
    lift_global_decs (REVERSE ds) base init ∧ lift_global_decs (REVERSE ys) base last ∧
    t.c = last.c ∧
    (∀ i, (∀ z, i = Short z → DELETE (exp_free_names d) x z) →
      nsLookup t.v i = nsLookup (nsBindList ls last.v) i) ∧
    check_exp_constructors t.c d ∧ lift_scope R (fdomsub f x) b r (n,ds,u) s init ls ∧
    ∀ p q, FLOOKUP r p = some q ∧ q ≠ p → ∀ z, exp_names e z ∨ z = x → q ≠ z
/- HOL4: Definition lift_rec_certificate_def:
  lift_rec_certificate R source funs target funs' ren ⇔
  ∃trees limit captures bound n ds used n1 ds1 used1 base initial final locals.
    annotate_funs [] funs = (trees,limit,captures) ∧
    EVERY (λ(f,x,e). source_dce$no_Open e ∧ check_exp_constructors source.c e) funs ∧
    ALL_DISTINCT (MAP FST funs) ∧ ALL_DISTINCT (MAP FST funs') ∧
    LIST_REL (λf f'. rename_var ren (Short f) = (Short f':(mlstring,mlstring) id))
      (MAP FST funs) (MAP FST funs') ∧
    limit ≤ n ∧ lift_state_fresh (n,ds,used) ∧
    lift_funs (bind_all (MAP FST funs) bound) ren (n,ds,used)
      (ZIP (MAP FST funs',MAP (FST o SND) funs)) trees = (funs',n1,ds1,used1) ∧
    lift_global_decs (REVERSE ds) base initial ∧
    lift_global_decs (REVERSE ds1) base final ∧
    target.c = final.c ∧
    (∀id. (∀name. id = Short name ⇒
        name ∈ (exp_free_names_funs funs' DIFF set (MAP FST funs'))) ⇒
      nsLookup target.v id = nsLookup (nsBindList locals final.v) id) ∧
    EVERY (λ(f,x,e). check_exp_constructors target.c e) funs' ∧
    lift_scope R (delete_all (MAP FST funs) captures) bound ren (n,ds,used)
      source initial locals ∧
    (∀name renamed. name ∈ FDOM captures ∧
      [HOL4 proof text removed]
      (MEM name (MAP FST funs) ⇔ MEM renamed (MAP FST funs'))) ∧
    (∀name k. name ∈ FDOM captures ∧ n ≤ k ⇒
      rename_var ren (Short name) ≠ (Short (make_name k):(mlstring,mlstring) id)) ∧
    (∀name renamed. FLOOKUP ren name = SOME renamed ∧ renamed ≠ name ⇒
      ∀original. original ∈ exp_names_funs funs ⇒ renamed ≠ original)
End -/
def lift_rec_certificate (R : VR) (s : EnvV) (fs : Funs) (t : EnvV) (gs : Funs) (r : Ren) :=
  let xs := fs.map Prod.fst
  let zs := gs.map Prod.fst
  ∃ ts k f b n ds u m ys w base init last ls,
    annotate_funs [] fs = (ts,k,f) ∧
    EVERY (fun z => source_dce.no_Open z.2.2 ∧ check_exp_constructors s.c z.2.2) fs ∧
    ALL_DISTINCT xs ∧ ALL_DISTINCT zs ∧
    LIST_REL (fun x y => rename_var r (Short x) = Short y) xs zs ∧
    k ≤ n ∧ lift_state_fresh (n,ds,u) ∧
    lift_funs (bind_all xs b) r (n,ds,u) (ZIP (zs,fs.map fun z => z.2.1)) ts = (gs,m,ys,w) ∧
    lift_global_decs (REVERSE ds) base init ∧ lift_global_decs (REVERSE ys) base last ∧
    t.c = last.c ∧
    (∀ i, (∀ z, i = Short z → DIFF (exp_free_names_funs gs) (LIST_TO_SET zs) z) →
      nsLookup t.v i = nsLookup (nsBindList ls last.v) i) ∧
    EVERY (fun z => check_exp_constructors t.c z.2.2) gs ∧
    lift_scope R (delete_all xs f) b r (n,ds,u) s init ls ∧
    (∀ x y, FDOM f x ∧ rename_var r (Short x) = Short y → (x ∈ xs ↔ y ∈ zs)) ∧
    (∀ x j, FDOM f x ∧ n ≤ j → rename_var r (Short x) ≠ Short (make_name j)) ∧
    ∀ x y, FLOOKUP r x = some y ∧ y ≠ x → ∀ z, exp_names_funs fs z → y ≠ z
/- HOL4: Definition lift_runtime_env_def:
  lift_runtime_env R (env:v sem_env) (env':v sem_env) ⇔
    env.c = env'.c ∧
    (∀path. nsLookupMod env.v path = NONE ⇔ nsLookupMod env'.v path = NONE) ∧
    ∀id. OPTREL R (nsLookup env.v id) (nsLookup env'.v id)
End -/
def lift_runtime_env (R : VR) (s t : EnvV) :=
  s.c = t.c ∧ (∀ p, nsLookupMod s.v p = none ↔ nsLookupMod t.v p = none) ∧
  ∀ i, OPTREL R (nsLookup s.v i) (nsLookup t.v i)
/- HOL4: Definition lift_closure_certificate_def:
  lift_closure_certificate R v w ⇔
    (∃env x e env' e'.
      v = Closure env x e ∧ w = Closure env' x e' ∧
      lift_function_certificate R env x e env' e') ∨
    (∃env x e env'.
      v = Closure env x e ∧ w = Closure env' x e ∧
      lift_runtime_env R env env') ∨
    (∃env funs f env' funs' f' ren.
      v = Recclosure env funs f ∧ w = Recclosure env' funs' f' ∧
      lift_rec_certificate R env funs env' funs' ren ∧
      MEM f (MAP FST funs) ∧ MEM f' (MAP FST funs') ∧
      rename_var ren (Short f) = (Short f':(mlstring,mlstring) id)) ∨
    (∃env funs f env'.
      v = Recclosure env funs f ∧ w = Recclosure env' funs f ∧
      lift_runtime_env R env env')
End -/
def lift_closure_certificate (R : VR) (a b : v) :=
  (∃ s x e t d, a = Closure s x e ∧ b = Closure t x d ∧ lift_function_certificate R s x e t d) ∨
  (∃ s x e t, a = Closure s x e ∧ b = Closure t x e ∧ lift_runtime_env R s t) ∨
  (∃ s fs x t gs y r, a = Recclosure s fs x ∧ b = Recclosure t gs y ∧
    lift_rec_certificate R s fs t gs r ∧ x ∈ fs.map Prod.fst ∧ y ∈ gs.map Prod.fst ∧
    rename_var r (Short x) = Short y) ∨
  (∃ s fs x t, a = Recclosure s fs x ∧ b = Recclosure t fs x ∧ lift_runtime_env R s t)
/- HOL4: Inductive lift_runtime_rel:
  (∀v w.
    lift_value_rel (lift_closure_certificate lift_runtime_rel)
      (lift_runtime_env lift_runtime_rel) v w ⇒ lift_runtime_rel v w)
End -/
def lift_runtime_rel (a b : v) :=
  ∀ R : VR, (∀ x y, lift_value_rel (lift_closure_certificate R) (lift_runtime_env R) x y → R x y) → R a b
/- HOL4: Definition lift_decs_avoid_def:
  lift_decs_avoid (names:mlstring set) ds ⇔
    (∀loc name e. MEM (Dlet loc (Pvar name) e) ds ⇒ name ∉ names) ∧
    (∀loc funs name. MEM (Dletrec loc funs) ds ∧ MEM name (MAP FST funs) ⇒
      name ∉ names)
End -/
def lift_decs_avoid (ns : set varN) (ds : List dec) :=
  (∀ l x e, Dlet l (Pvar x) e ∈ ds → ¬ ns x) ∧
  ∀ l fs x, Dletrec l fs ∈ ds ∧ x ∈ fs.map Prod.fst → ¬ ns x
/- HOL4: Definition lift_state_decs_avoid_def:
  lift_state_decs_avoid (n:num,ds:dec list,used:mlstring |-> unit)
    (n1:num,ds1:dec list,used1:mlstring |-> unit) ⇔
    ∃extra. ds1 = extra ++ ds ∧ lift_decs_avoid (FDOM used) extra
End -/
def lift_state_decs_avoid (s t : St) :=
  ∃ ds, t.2.1 = ds ++ s.2.1 ∧ lift_decs_avoid (FDOM s.2.2) ds
/- HOL4: Definition lift_renamed_names_def:
  lift_renamed_names ren names =
    {name | ∃original. original ∈ names ∧
      rename_var ren (Short original) = (Short name:(mlstring,mlstring) id)}
End -/
def lift_renamed_names (r : Ren) (ns : set varN) : set varN :=
  fun x => ∃ y, ns y ∧ rename_var r (Short y) = Short x
/- HOL4: Definition lift_eval_refinement_def:
  lift_eval_refinement R D success_rel source target ⇔
    SND source = Rerr (Rabort Rtype_error) ∨
    lift_eval_result_rel R D success_rel source target
End -/
def lift_eval_refinement {φ α β : Type} (R : VR) (D : DR) (f : α → β → Prop)
    (a : state φ × result α v) (b : state φ × result β v) :=
  a.2 = Rerr (Rabort Rtype_error) ∨ lift_eval_result_rel R D f a b
/- HOL4: Inductive lift_declared_value:
  (∀ds lit. lift_declared_value ds (Lit lit)) ∧
  (∀ds arg body. lift_declared_value ds (Fun arg body)) ∧
  (∀ds loc name body. MEM (Dlet loc (Pvar name) body) ds ⇒
    lift_declared_value ds (Var (Short name))) ∧
  (∀ds cn es. EVERY (lift_declared_value ds) es ⇒
    lift_declared_value ds (Con cn es))
End -/
def lift_declared_value (ds : List dec) (e : exp) :=
  ∀ P : exp → Prop, (∀ l, P (Lit l)) → (∀ x b, P (Fun x b)) →
    (∀ l x b, Dlet l (Pvar x) b ∈ ds → P (Ident (Short x))) →
    (∀ c es, EVERY P es → P (Con c es)) → P e
/- HOL4: Definition lift_app_sim_def:
  lift_app_sim (:'ffi) clock D ⇔
    ∀op es es' (s:'ffi evalSem$state) s' env env'.
      s.clock ≤ clock ∧ lift_state_rel lift_runtime_rel D s s' ∧
      lift_eval_refinement lift_runtime_rel D (LIST_REL lift_runtime_rel)
        (evaluate s env (REVERSE es)) (evaluate s' env' (REVERSE es')) ⇒
      lift_eval_refinement lift_runtime_rel D (LIST_REL lift_runtime_rel)
        (evaluate s env [App op es]) (evaluate s' env' [App op es'])
End -/
def lift_app_sim {φ : Type} (_ : itself φ) (clock : Nat) (D : DR) :=
  ∀ o es es' (s : state φ) t a b, s.clock ≤ clock ∧ lift_state_rel lift_runtime_rel D s t ∧
    lift_eval_refinement lift_runtime_rel D (LIST_REL lift_runtime_rel)
      (evalSem.evaluate s a (REVERSE es)) (evalSem.evaluate t b (REVERSE es')) →
    lift_eval_refinement lift_runtime_rel D (LIST_REL lift_runtime_rel)
      (evalSem.evaluate s a [App o es]) (evalSem.evaluate t b [App o es'])
/- HOL4: Definition lift_exp_sim_def:
  lift_exp_sim (:'ffi) clock D e ⇔
    ∀tree limit captures mode bound ren n ds used compiled n1 ds1 used1 base initial.
      annotate_exp [] e = (tree,limit,captures) ∧ source_dce$no_Open e ∧
      check_exp_constructors base.c e ∧ limit ≤ n ∧ lift_state_fresh (n,ds,used) ∧
      lift_global_decs (REVERSE ds) base initial ∧
      (∀name renamed. FLOOKUP ren name = SOME renamed ∧ renamed ≠ name ⇒
        ∀original. original ∈ exp_names e ⇒ renamed ≠ original) ∧
      (lower_exp mode bound ren (n,ds,used) tree = (compiled,n1,ds1,used1) ∨
       lift_exp mode bound ren (n,ds,used) tree = (compiled,n1,ds1,used1)) ⇒
      ∃final.
        lift_global_decs (REVERSE ds1) base final ∧
        ∀source locals.
          lift_scope lift_runtime_rel captures bound ren (n,ds,used) source initial locals ⇒
          lift_scope lift_runtime_rel captures bound ren (n1,ds1,used1) source final locals ∧
          ∀(s:'ffi evalSem$state) s' target.
            s.clock ≤ clock ∧ lift_state_rel lift_runtime_rel D s s' ∧
            target.c = final.c ∧
            (∀id. (∀name. id = Short name ⇒ name ∈ exp_free_names compiled) ⇒
              nsLookup target.v id = nsLookup (nsBindList locals final.v) id) ⇒
            lift_eval_refinement lift_runtime_rel D (LIST_REL lift_runtime_rel)
              (evaluate s source [e]) (evaluate s' target [compiled])
End -/
def lift_exp_sim {φ : Type} (_ : itself φ) (clock : Nat) (D : DR) (e : exp) :=
  ∀ tree k f mode b r n ds u d m ys w (base init : EnvV),
    annotate_exp [] e = (tree,k,f) ∧ source_dce.no_Open e ∧ check_exp_constructors base.c e ∧
    k ≤ n ∧ lift_state_fresh (n,ds,u) ∧ lift_global_decs (REVERSE ds) base init ∧
    (∀ x y, FLOOKUP r x = some y ∧ y ≠ x → ∀ z, exp_names e z → y ≠ z) ∧
    (lower_exp mode b r (n,ds,u) tree = (d,m,ys,w) ∨ lift_exp mode b r (n,ds,u) tree = (d,m,ys,w)) →
    ∃ last, lift_global_decs (REVERSE ys) base last ∧
      ∀ a ls, lift_scope lift_runtime_rel f b r (n,ds,u) a init ls →
        lift_scope lift_runtime_rel f b r (m,ys,w) a last ls ∧
        ∀ (s t : state φ) (g : EnvV), s.clock ≤ clock ∧ lift_state_rel lift_runtime_rel D s t ∧
          g.c = last.c ∧ (∀ i, (∀ x, i = Short x → exp_free_names d x) →
            nsLookup g.v i = nsLookup (nsBindList ls last.v) i) →
          lift_eval_refinement lift_runtime_rel D (LIST_REL lift_runtime_rel)
            (evalSem.evaluate s a [e]) (evalSem.evaluate t g [d])
/- HOL4: Definition lift_body_refinement_def:
  lift_body_refinement D (caller:'ffi evalSem$state) source body target body' ⇔
    ∀(s:'ffi evalSem$state) s'.
      s.clock < caller.clock ∧ lift_state_rel lift_runtime_rel D s s' ⇒
      lift_eval_refinement lift_runtime_rel D (LIST_REL lift_runtime_rel)
        (evaluate s source [body]) (evaluate s' target [body'])
End -/
def lift_body_refinement {φ : Type} (D : DR) (c : state φ) (a : EnvV) (e : exp) (b : EnvV) (d : exp) :=
  ∀ s t : state φ, s.clock < c.clock ∧ lift_state_rel lift_runtime_rel D s t →
    lift_eval_refinement lift_runtime_rel D (LIST_REL lift_runtime_rel)
      (evalSem.evaluate s a [e]) (evalSem.evaluate t b [d])
/- HOL4: Definition lift_declare_env_rel_def:
  lift_declare_env_rel D ⇔
    ∀eval_state eval_state' env env'.
      D eval_state eval_state' ∧ lift_runtime_env lift_runtime_rel env env' ⇒
      OPTREL (λ(value,next_state) (value',next_state').
        lift_runtime_rel value value' ∧ D next_state next_state')
        (declare_env eval_state env) (declare_env eval_state' env')
End -/
def lift_declare_env_rel (D : DR) :=
  ∀ s t a b, D s t ∧ lift_runtime_env lift_runtime_rel a b →
    OPTREL (fun x y => lift_runtime_rel x.1 y.1 ∧ D x.2 y.2) (declare_env s a) (declare_env t b)
/- HOL4: Definition lift_no_init_def:
  lift_no_init D ⇔
    ∀es es'. D es es' ⇒
      (∀r. es ≠ SOME (EvalPending r)) ∧ (∀r. es' ≠ SOME (EvalPending r)) ∧
      (∀r. es ≠ SOME (EvalRun r)) ∧ (∀r. es' ≠ SOME (EvalRun r))
End -/
def lift_no_init (D : DR) :=
  ∀ s t, D s t → (∀ r, s ≠ some (EvalPending r)) ∧ (∀ r, t ≠ some (EvalPending r)) ∧
    (∀ r, s ≠ some (EvalRun r)) ∧ (∀ r, t ≠ some (EvalRun r))
/- HOL4: Definition lift_eval_decs_state_rel_def:
  lift_eval_decs_state_rel es es' ⇔
    es = es' ∧ (∀x. es = SOME x ⇒ ∃ev. x = EvalDecs ev)
End -/
def lift_eval_decs_state_rel (s t : Option eval_state) :=
  s = t ∧ ∀ x, s = some x → ∃ ev, x = EvalDecs ev
/- HOL4: Definition lift_adjust_decs_rel_def:
  lift_adjust_decs_rel C es es' ⇔
    es' = OPTION_MAP (adjust_es compile_decs C) es ∧
    decs_factor_es compile_decs C es
End -/
def lift_adjust_decs_rel (C : compiler_fun) (s t : Option eval_state) :=
  t = s.map (adjust_es compile_decs C) ∧ decs_factor_es compile_decs C s


/- HOL4: FLOOKUP (delete_all xs fm) x =
    if MEM x xs then NONE else FLOOKUP fm x -/
theorem delete_all_lookup : FLOOKUP (delete_all xs fm) x =
    if MEM x xs then none else FLOOKUP fm x := by
  induction xs generalizing fm with
  | nil => simp [delete_all]
  | cons y ys ih =>
      by_cases h : x = y
      · subst y
        simp [delete_all, fdomsub, DRESTRICT, FLOOKUP, COMPL, INSERT, EMPTY]
      · simpa [delete_all, fdomsub, DRESTRICT, FLOOKUP, COMPL, INSERT, EMPTY, h,
          List.mem_cons] using (ih (fm := fm))

/- HOL4: FLOOKUP (bind_all xs fm) x =
    if MEM x xs then SOME () else FLOOKUP fm x -/
theorem bind_all_lookup : FLOOKUP (bind_all xs fm) x =
    if MEM x xs then some () else FLOOKUP fm x := by
  induction xs generalizing fm with
  | nil => simp [bind_all]
  | cons y ys ih =>
      simp only [bind_all]
      rw [ih]
      by_cases h : x = y <;> simp [FUPDATE, FLOOKUP, List.mem_cons, h, or_comm]

/- HOL4: maps_disjoint fvs bound ⇔ DISJOINT (FDOM fvs) (FDOM bound) -/
theorem maps_disjoint_domains : maps_disjoint fvs bound ↔ DISJOINT (FDOM fvs) (FDOM bound) := by
  unfold maps_disjoint DISJOINT
  constructor
  · intro h
    funext a
    apply propext
    change (_ ∧ _) ↔ False
    refine iff_false_intro ?_
    rintro ⟨ha,hb⟩
    have h' := congrArg (fun m => FLOOKUP m a) h
    simp [str_empty, FEMPTY, DRESTRICT, FLOOKUP, hb] at h'
    simp [FDOM, ← h'] at ha
  · intro h
    apply Aux.M8PartA.fmap_ext
    intro a
    by_cases hb : FDOM bound a
    · have ha := congrFun h a
      simp [INTER, EMPTY, hb] at ha
      simp_all [str_empty, FEMPTY, DRESTRICT, FLOOKUP, FDOM]
    · simp [str_empty, FEMPTY, DRESTRICT, FLOOKUP, hb]

/- HOL4: rename_var FEMPTY id = id -/
theorem rename_var_empty : rename_var FEMPTY i = i := by
  cases i <;> simp [rename_var, FEMPTY, FLOOKUP]

/- HOL4: rename_var (fdomsub ren x) (Short x) = Short x -/
theorem rename_var_shadow : rename_var (fdomsub ren x) (Short x) = Short x := by
  simp [rename_var, fdomsub, DRESTRICT, FLOOKUP, COMPL, INSERT, EMPTY]

/- HOL4: rename_var (ren |+ (x,y)) (Short x) = Short y -/
theorem rename_var_bind : rename_var (FUPDATE ren (x,y)) (Short x) = Short y := by
  simp [rename_var, FUPDATE, FLOOKUP]

/- HOL4: bump x n ≤ m ⇒ make_name m ≠ x -/
theorem bump_make_name : bump x n ≤ m → make_name m ≠ x := by
  intro h heq
  have hp : isPrefix constant_prefix x := by
    rw [← heq, isprefix_strcat]
    exact ⟨_, rfl⟩
  have hlen := congrArg strlen heq
  simp only [make_name, strlen_strcat, strlen_implode, LENGTH,
    List.length_replicate] at hlen
  simp only [bump, if_pos hp] at h
  omega

/- HOL4: n ≤ bump x n -/
theorem bump_le : n ≤ bump x n := by
  simp [bump]
  split <;> omega

/- HOL4: n ≤ m ⇒ bump x n ≤ bump x m -/
theorem bump_mono : n ≤ m → bump x n ≤ bump x m := by
  intro h
  simp only [bump]
  split <;> omega

/- HOL4: bump x n ≤ m ⇒ n ≤ m ∧ bump x 0 ≤ m -/
theorem bump_le_imp : bump x n ≤ m → n ≤ m ∧ bump x 0 ≤ m := by
  intro h
  constructor
  · exact Nat.le_trans (bump_le) h
  · exact Nat.le_trans (bump_mono (Nat.zero_le n)) h

/- HOL4: n ≤ bump_all xs n -/
theorem bump_all_le : n ≤ bump_all xs n := by
  induction xs generalizing n with
  | nil => simp [bump_all]
  | cons x xs ih =>
      simp only [bump_all]
      exact Nat.le_trans (bump_le) (ih)

/- HOL4: ∀e t tree limit captures.
    annotate_exp t e = (tree,limit,captures) ⇒
    ∀(s:'ffi evalSem$state) env.
      evaluate s env [tree_exp tree] = evaluate s env [e] -/
theorem annotate_exp_evaluate : ∀ e t tree limit captures,
    annotate_exp t e = (tree,limit,captures) →
    ∀ (s : evalSem.state φ) env,
      evaluate s env [tree_exp tree] = evaluate s env [e] := by
  intro e
  induction e using (_root_.measure (sizeOf : exp → Nat)).wf.induction with
  | h e ih =>
    intro t tree limit captures ha
    cases e with
    | Tannot e a =>
      rw [annotate_exp] at ha
      have hi := ih e (show sizeOf e < sizeOf (Tannot e a) by simp <;> omega) t tree limit captures ha
      intro s env
      rw [hi,evalSem.evaluate]
    | Lannot e a =>
      rw [annotate_exp] at ha
      have hi := ih e (show sizeOf e < sizeOf (Lannot e a) by simp <;> omega) t tree limit captures ha
      intro s env
      rw [hi,evalSem.evaluate]
    | Ident i =>
      cases i <;> simp only [annotate_exp,Prod.mk.injEq] at ha <;>
        rw [← ha.1] <;> intros <;> rfl
    | _ =>
      simp only [annotate_exp,Prod.mk.injEq] at ha
      rw [← ha.1]
      intros; rfl

/- HOL4: annotate_exp t (Assert e sa) = (tree,limit,captures) ⇒
  lift_exp mode bound ren st tree =
    lift_exp mode bound ren st (FST (annotate_exp t e)) ∧
  lower_exp mode bound ren st tree =
    lift_exp mode bound ren st (FST (annotate_exp t e)) -/
theorem lift_exp_Assert : annotate_exp t (Assert e sa) = (tree,limit,captures) →
  lift_exp mode bound ren st tree =
    lift_exp mode bound ren st (Prod.fst (annotate_exp t e)) ∧
  lower_exp mode bound ren st tree =
    lift_exp mode bound ren st (Prod.fst (annotate_exp t e)) := by
  intro h
  rw [annotate_exp] at h
  generalize annotate_exp t e = z at *
  rcases z with ⟨a,n,f⟩
  cases h
  simp [lift_exp,lower_exp]

/- HOL4: ∀e t tree limit captures.
    annotate_exp t e = (tree,limit,captures) ⇒
    annotate_exp t (tree_exp tree) = (tree,limit,captures) -/
theorem annotate_exp_reannotate : ∀ e t tree limit captures,
    annotate_exp t e = (tree,limit,captures) →
    annotate_exp t (tree_exp tree) = (tree,limit,captures) := by
  intro e
  induction e using (_root_.measure (sizeOf : exp → Nat)).wf.induction with
  | h e ih =>
    intro t tree limit captures ha
    cases e with
    | Tannot e a =>
      rw [annotate_exp] at ha
      have hi := ih e (show sizeOf e < sizeOf (Tannot e a) by simp <;> omega) t tree limit captures ha
      exact hi
    | Lannot e a =>
      rw [annotate_exp] at ha
      have hi := ih e (show sizeOf e < sizeOf (Lannot e a) by simp <;> omega) t tree limit captures ha
      exact hi
    | Ident i =>
      cases i <;> simp only [annotate_exp,Prod.mk.injEq] at ha <;>
        rw [← ha.1] <;> exact (by simpa only [tree_exp,annotate_exp,Prod.mk.injEq,true_and] using ha.2)
    | _ =>
      have hb := ha
      simp only [annotate_exp,Prod.mk.injEq] at ha
      rw [← ha.1] at hb ⊢
      exact hb

/- HOL4: (∀t es trees n fvs.
     annotate_exps t es = (trees,n,fvs) ⇒ LENGTH trees = LENGTH es) ∧
  (∀t pes trees n fvs.
     annotate_pes t pes = (trees,n,fvs) ⇒ LENGTH trees = LENGTH pes) ∧
  (∀t funs trees n fvs.
     annotate_funs t funs = (trees,n,fvs) ⇒ LENGTH trees = LENGTH funs) -/
theorem annotate_LENGTH : (∀ t es trees n fvs,
     annotate_exps t es = (trees,n,fvs) → LENGTH trees = LENGTH es) ∧
  (∀ t pes trees n fvs,
     annotate_pes t pes = (trees,n,fvs) → LENGTH trees = LENGTH pes) ∧
  (∀ t funs trees n fvs,
     annotate_funs t funs = (trees,n,fvs) → LENGTH trees = LENGTH funs) := by
  refine ⟨?_,?_,?_⟩
  · intro t xs
    induction xs with
    | nil => intro trees n f h; cases h; rfl
    | cons a xs ih =>
      intro trees n f h
      obtain ⟨tr,l,u,he⟩ : ∃ tr l u, annotate_exp t a = (tr,l,u) := ⟨_,_,_,rfl⟩
      obtain ⟨ts,m,w,ht⟩ : ∃ ts m w, annotate_exps t xs = (ts,m,w) := ⟨_,_,_,rfl⟩
      rw [annotate_exps, he] at h
      by_cases hnil : xs = []
      · subst xs
        simp only [if_true,Prod.mk.injEq] at h
        rw [← h.1]
        rfl
      simp only [if_neg hnil] at h
      rw [ht] at h
      cases h
      exact congrArg Nat.succ (ih _ _ _ ht)
  · intro t xs
    induction xs with
    | nil => intro trees n f h; cases h; rfl
    | cons a xs ih =>
      intro trees n f h
      rcases a with ⟨p,e⟩
      obtain ⟨tr,l,u,he⟩ : ∃ tr l u, annotate_exp t e = (tr,l,u) := ⟨_,_,_,rfl⟩
      obtain ⟨ts,m,w,ht⟩ : ∃ ts m w, annotate_pes t xs = (ts,m,w) := ⟨_,_,_,rfl⟩
      rw [annotate_pes, he] at h
      rw [ht] at h
      cases h
      exact congrArg Nat.succ (ih _ _ _ ht)
  · intro t xs
    induction xs with
    | nil => intro trees n f h; cases h; rfl
    | cons a xs ih =>
      intro trees n f h
      rcases a with ⟨name,x,e⟩
      obtain ⟨tr,l,u,he⟩ : ∃ tr l u, annotate_exp t e = (tr,l,u) := ⟨_,_,_,rfl⟩
      obtain ⟨ts,m,w,ht⟩ : ∃ ts m w, annotate_funs t xs = (ts,m,w) := ⟨_,_,_,rfl⟩
      rw [annotate_funs, he] at h
      rw [ht] at h
      cases h
      exact congrArg Nat.succ (ih _ _ _ ht)

/- HOL4: make_name n = make_name m ⇔ n = m -/
theorem make_name_injective : make_name n = make_name m ↔ n = m := by
  constructor
  · intro h
    have hlen := congrArg strlen h
    simp only [make_name, strlen_strcat, strlen_implode, LENGTH,
      List.length_replicate] at hlen
    omega
  · rintro rfl
    rfl

/- HOL4: bump x 0 ≤ n ∧
  (∀k. n ≤ k ⇒ FLOOKUP used (make_name k) = NONE) ∧
  choose_name bound x (n,ds,used) = (y,n1,ds1,used1) ⇒
  n ≤ n1 ∧ ds1 = ds ∧ FLOOKUP used y = NONE ∧
  used1 = used |+ (x,()) |+ (y,()) ∧
  (∀k. n1 ≤ k ⇒ FLOOKUP used1 (make_name k) = NONE) -/
theorem choose_name_fresh : bump x 0 ≤ n ∧
  (∀ k, n ≤ k → FLOOKUP used (make_name k) = none) ∧
  choose_name bound x (n,ds,used) = (y,n1,ds1,used1) →
  n ≤ n1 ∧ ds1 = ds ∧ FLOOKUP used y = none ∧
  used1 = FUPDATE (FUPDATE used (x,())) (y,()) ∧
  (∀ k, n1 ≤ k → FLOOKUP used1 (make_name k) = none) := by
  rintro ⟨hx,hu,h⟩
  simp only [choose_name] at h
  split at h
  · rename_i hp
    rcases Prod.mk.inj h with ⟨rfl,ht⟩
    cases ht
    refine ⟨Nat.le_refl _,rfl,hp.1,?_,?_⟩
    · apply Aux.M8PartA.fmap_ext
      intro a
      by_cases ha : a = x <;> simp [FLOOKUP,FUPDATE,ha]
    · intro k hk
      have he := bump_make_name (Nat.le_trans hx hk)
      simpa [FLOOKUP,FUPDATE,he] using hu k hk
  · cases h
    refine ⟨Nat.le_succ _,rfl,hu n (Nat.le_refl _),rfl,?_⟩
    intro k hk
    have he := bump_make_name (Nat.le_trans hx (show n ≤ k by omega))
    have hn : k ≠ n := by omega
    simpa [FLOOKUP,FUPDATE,he,make_name_injective,hn] using hu k (by omega)

/- HOL4: FDOM (delete_all xs fm) = FDOM fm DIFF set xs -/
theorem delete_all_domain : FDOM (delete_all xs fm) = DIFF (FDOM fm) (LIST_TO_SET xs) := by
  funext x
  apply propext
  change (FLOOKUP (delete_all xs fm) x).isSome ↔ _
  rw [delete_all_lookup]
  by_cases hx : MEM x xs <;> simp [hx, DIFF, FDOM, FLOOKUP, LIST_TO_SET]

/- HOL4: delete_all names FEMPTY = FEMPTY -/
theorem delete_all_empty {α : Type} : delete_all names (FEMPTY : fmap mlstring α) = FEMPTY := by
  apply Aux.M8PartA.fmap_ext
  intro x
  rw [delete_all_lookup]
  simp [FLOOKUP, FEMPTY]

/- HOL4: (∀n p. n ≤ bump_pat n p) ∧
  (∀n ps. n ≤ bump_pats n ps) -/
theorem bump_patterns_le : (∀ n p, n ≤ bump_pat n p) ∧
  (∀ n ps, n ≤ bump_pats n ps) := by
  have both : ∀ k,
      (∀ p, sizeOf p < k → ∀ n, n ≤ bump_pat n p) ∧
      (∀ ps, sizeOf ps < k → ∀ n, n ≤ bump_pats n ps) := by
    intro k
    induction k with
    | zero => constructor <;> intros <;> omega
    | succ k ih =>
      constructor
      · intro p hp n
        cases p <;> simp only [bump_pat]
        all_goals first
          | exact Nat.le_refl _
          | exact bump_le
          | exact ih.1 _ (by simp at hp; omega) _
          | exact ih.2 _ (by simp at hp; omega) _
          | exact Nat.le_trans bump_le (ih.1 _ (by simp at hp; omega) _)
      · rintro (_|⟨p,ps⟩) hp n
        · exact Nat.le_refl _
        · simp at hp
          exact Nat.le_trans (ih.1 p (by omega) n) (ih.2 ps (by omega) _)
  exact ⟨fun n p => (both _).1 p (Nat.lt_succ_self _) n,
    fun n ps => (both _).2 ps (Nat.lt_succ_self _) n⟩

/- HOL4: (∀t e tree n fvs x.
     annotate_exp t e = (tree,n,fvs) ∧ x ∈ FDOM fvs ⇒ bump x 0 ≤ n) ∧
  (∀t es trees n fvs x.
     annotate_exps t es = (trees,n,fvs) ∧ x ∈ FDOM fvs ⇒ bump x 0 ≤ n) ∧
  (∀t pes trees n fvs x.
     annotate_pes t pes = (trees,n,fvs) ∧ x ∈ FDOM fvs ⇒ bump x 0 ≤ n) ∧
  (∀t funs trees n fvs x.
     annotate_funs t funs = (trees,n,fvs) ∧ x ∈ FDOM fvs ⇒ bump x 0 ≤ n) -/
theorem annotate_free_name_bound : (∀ t e tree n fvs x,
     annotate_exp t e = (tree,n,fvs) ∧ x ∈ FDOM fvs → bump x 0 ≤ n) ∧
  (∀ t es trees n fvs x,
     annotate_exps t es = (trees,n,fvs) ∧ x ∈ FDOM fvs → bump x 0 ≤ n) ∧
  (∀ t pes trees n fvs x,
     annotate_pes t pes = (trees,n,fvs) ∧ x ∈ FDOM fvs → bump x 0 ≤ n) ∧
  (∀ t funs trees n fvs x,
     annotate_funs t funs = (trees,n,fvs) ∧ x ∈ FDOM fvs → bump x 0 ≤ n) := by
  have un : ∀ u v : Names, FDOM (FUNION u v) = UNION (FDOM u) (FDOM v) := by
    intro u v
    funext x
    cases h : u.look x <;> simp [FDOM,FUNION,UNION,h]
  have sub : ∀ (u : Names) x, FDOM (fdomsub u x) = DELETE (FDOM u) x := by
    intro u x
    funext z
    by_cases h : z = x <;> simp [FDOM,fdomsub,DRESTRICT,COMPL,INSERT,DELETE,EMPTY,h]
  suffices h : ∀ t, (∀ e tree n fvs x,
       annotate_exp t e = (tree,n,fvs) ∧ x ∈ FDOM fvs → bump x 0 ≤ n) ∧
      (∀ pes trees n fvs x,
       annotate_pes t pes = (trees,n,fvs) ∧ x ∈ FDOM fvs → bump x 0 ≤ n) ∧
      (∀ funs trees n fvs x,
       annotate_funs t funs = (trees,n,fvs) ∧ x ∈ FDOM fvs → bump x 0 ≤ n) ∧
      (∀ es trees n fvs x,
       annotate_exps t es = (trees,n,fvs) ∧ x ∈ FDOM fvs → bump x 0 ≤ n) by
    exact ⟨fun t => (h t).1,fun t => (h t).2.2.2,fun t => (h t).2.1,fun t => (h t).2.2.1⟩
  intro t
  apply annotate_exp.mutual_induct t
  · rintro l _ _ _ z ⟨he,hz⟩
    rw [annotate_exp] at he
    cases he
    change FDOM str_empty z at hz
    cases hz
  · rintro c es a n u ha i _ _ _ z ⟨he,hz⟩
    rw [annotate_exp, ha] at he
    cases he
    exact i _ _ _ _ ⟨ha,hz⟩
  · rintro f e a n u ha i _ _ _ z ⟨he,hz⟩
    rw [annotate_exp, ha] at he
    cases he
    change FDOM _ _ at hz
    rw [sub] at hz
    exact Nat.le_trans (i _ _ _ _ ⟨ha,hz.1⟩) bump_le
  · rintro fs e a n u ha b m v hb i j _ _ _ z ⟨he,hz⟩
    rw [annotate_exp, ha, hb] at he
    cases he
    change FDOM _ _ at hz
    rw [delete_all_domain,un] at hz
    apply Nat.le_trans _ bump_all_le
    rcases hz.1 with hx|hx
    · exact Nat.le_trans (j _ _ _ _ ⟨hb,hx⟩) (Nat.le_max_right _ _)
    · exact Nat.le_trans (i _ _ _ _ ⟨ha,hx⟩) (Nat.le_max_left _ _)
  · rintro id s n h _ _ _ z ⟨he,hz⟩
    change FDOM _ _ at hz
    cases id <;> simp only [annotate_exp,Prod.mk.injEq] at he <;>
      rw [← he.2.2] at hz <;> rw [← he.2.1] <;> simp [FDOM,FUPDATE,str_empty,FEMPTY] at hz
    rw [hz]
    exact Nat.le_refl _
  · rintro o es a n u ha i _ _ _ z ⟨he,hz⟩
    rw [annotate_exp, ha] at he
    cases he
    exact i _ _ _ _ ⟨ha,hz⟩
  · rintro l e d a n u ha b m v hb i j _ _ _ z ⟨he,hz⟩
    rw [annotate_exp, ha, hb] at he
    cases he
    change FDOM _ _ at hz
    rw [un] at hz
    rcases hz with hx|hx
    · exact Nat.le_trans (i _ _ _ _ ⟨ha,hx⟩) (Nat.le_max_left _ _)
    · exact Nat.le_trans (j _ _ _ _ ⟨hb,hx⟩) (Nat.le_max_right _ _)
  · rintro e d g a n u ha b m v hb c k w hc i j r _ _ _ z ⟨he,hz⟩
    rw [annotate_exp, ha, hb, hc] at he
    cases he
    change FDOM _ _ at hz
    rw [un,un] at hz
    rcases hz with hx|hx|hx
    · have := i _ _ _ _ ⟨ha,hx⟩; omega
    · have := j _ _ _ _ ⟨hb,hx⟩; omega
    · have := r _ _ _ _ ⟨hc,hx⟩; omega
  · rintro o e d a n u ha b m v hb i j _ _ _ z ⟨he,hz⟩
    rw [annotate_exp, ha, hb] at he
    cases he
    change FDOM _ _ at hz
    cases o <;> simp only [un] at hz ⊢
    · rcases hz with hx|hx
      · exact Nat.le_trans (i _ _ _ _ ⟨ha,hx⟩) (Nat.le_max_left _ _)
      · exact Nat.le_trans (j _ _ _ _ ⟨hb,hx⟩) (Nat.le_max_right _ _)
    · rw [sub] at hz
      apply Nat.le_trans _ bump_le
      rcases hz with hx|hx
      · exact Nat.le_trans (i _ _ _ _ ⟨ha,hx⟩) (Nat.le_max_left _ _)
      · exact Nat.le_trans (j _ _ _ _ ⟨hb,hx.1⟩) (Nat.le_max_right _ _)
  · rintro e a n u ha i _ _ _ z ⟨he,hz⟩
    rw [annotate_exp, ha] at he
    cases he
    exact i _ _ _ _ ⟨ha,hz⟩
  · rintro e ps a n u ha b m v hb i j _ _ _ z ⟨he,hz⟩
    rw [annotate_exp, ha, hb] at he
    cases he
    change FDOM _ _ at hz
    rw [un] at hz
    rcases hz with hx|hx
    · exact Nat.le_trans (i _ _ _ _ ⟨ha,hx⟩) (Nat.le_max_left _ _)
    · exact Nat.le_trans (j _ _ _ _ ⟨hb,hx⟩) (Nat.le_max_right _ _)
  · rintro e ps a n u ha b m v hb i j _ _ _ z ⟨he,hz⟩
    rw [annotate_exp, ha, hb] at he
    cases he
    change FDOM _ _ at hz
    rw [un] at hz
    rcases hz with hx|hx
    · exact Nat.le_trans (i _ _ _ _ ⟨ha,hx⟩) (Nat.le_max_left _ _)
    · exact Nat.le_trans (j _ _ _ _ ⟨hb,hx⟩) (Nat.le_max_right _ _)
  · rintro e d i _ _ _ z ⟨he,hz⟩
    rw [annotate_exp] at he
    exact i _ _ _ _ ⟨he,hz⟩
  · rintro e d i _ _ _ z ⟨he,hz⟩
    rw [annotate_exp] at he
    exact i _ _ _ _ ⟨he,hz⟩
  · rintro e sa a n u ha i _ _ _ z ⟨he,hz⟩
    rw [annotate_exp, ha] at he
    cases he
    exact i _ _ _ _ ⟨ha,hz⟩
  · rintro p e _ _ _ z ⟨he,hz⟩
    rw [annotate_exp] at he
    cases he
    change FDOM str_empty z at hz
    cases hz
  · rintro _ _ _ z ⟨he,hz⟩
    rw [annotate_pes] at he
    cases he
    change FDOM str_empty z at hz
    cases hz
  · rintro p e ps a n u ha b m v hb i j _ _ _ z ⟨he,hz⟩
    rw [annotate_pes, ha, hb] at he
    cases he
    change FDOM _ _ at hz
    rw [un,delete_all_domain] at hz
    rcases hz with hx|hx
    · exact Nat.le_trans (i _ _ _ _ ⟨ha,hx.1⟩) (Nat.le_trans (bump_patterns_le.1 _ _) (Nat.le_max_left _ _))
    · exact Nat.le_trans (j _ _ _ _ ⟨hb,hx⟩) (Nat.le_max_right _ _)
  · rintro _ _ _ z ⟨he,hz⟩
    rw [annotate_exps] at he
    cases he
    change FDOM str_empty z at hz
    cases hz
  · rintro e a n u ha i _ _ _ z ⟨he,hz⟩
    rw [annotate_exps, ha] at he
    simp only [if_true] at he
    cases he
    exact i _ _ _ _ ⟨ha,hz⟩
  · rintro e es a n u ha hn b m v hb i j _ _ _ z ⟨he,hz⟩
    simp only [annotate_exps, ha, if_neg hn, hb] at he
    cases he
    change FDOM _ _ at hz
    rw [un] at hz
    rcases hz with hx|hx
    · exact Nat.le_trans (i _ _ _ _ ⟨ha,hx⟩) (Nat.le_max_left _ _)
    · exact Nat.le_trans (j _ _ _ _ ⟨hb,hx⟩) (Nat.le_max_right _ _)
  · rintro _ _ _ z ⟨he,hz⟩
    rw [annotate_funs] at he
    cases he
    change FDOM str_empty z at hz
    cases hz
  · rintro f y e fs a n u ha b m v hb i j _ _ _ z ⟨he,hz⟩
    rw [annotate_funs, ha, hb] at he
    cases he
    change FDOM _ _ at hz
    rw [un,sub] at hz
    rcases hz with hx|hx
    · exact Nat.le_trans (i _ _ _ _ ⟨ha,hx.1⟩) (Nat.le_trans bump_le (Nat.le_trans bump_le (Nat.le_max_left _ _)))
    · exact Nat.le_trans (j _ _ _ _ ⟨hb,hx⟩) (Nat.le_max_right _ _)

/- HOL4: (∀t e tree n fvs.
     annotate_exp t e = (tree,n,fvs) ∧ tree_value tree ⇒ constant_exp e) ∧
  (∀t es trees n fvs.
     annotate_exps t es = (trees,n,fvs) ∧ EVERY tree_value trees ⇒
     EVERY constant_exp es) ∧
  (∀t pes trees n fvs.
     annotate_pes t pes = (trees,n,fvs) ∧ EVERY tree_value trees ⇒
     EVERY (λ(p,e). constant_exp e) pes) ∧
  (∀t funs trees n fvs.
     annotate_funs t funs = (trees,n,fvs) ∧ EVERY tree_value trees ⇒
     EVERY (λ(f,x,e). constant_exp e) funs) -/
theorem annotate_value_sound : (∀ t e tree n fvs,
     annotate_exp t e = (tree,n,fvs) ∧ tree_value tree → constant_exp e) ∧
  (∀ t es trees n fvs,
     annotate_exps t es = (trees,n,fvs) ∧ EVERY tree_value trees →
     EVERY constant_exp es) ∧
  (∀ t pes trees n fvs,
     annotate_pes t pes = (trees,n,fvs) ∧ EVERY tree_value trees →
     EVERY (fun (p,e) => constant_exp e) pes) ∧
  (∀ t funs trees n fvs,
     annotate_funs t funs = (trees,n,fvs) ∧ EVERY tree_value trees →
     EVERY (fun (f,x,e) => constant_exp e) funs) := by
  suffices h : ∀ t, (∀ e tree n fvs,
       annotate_exp t e = (tree,n,fvs) ∧ tree_value tree → constant_exp e) ∧
      (∀ pes trees n fvs,
       annotate_pes t pes = (trees,n,fvs) ∧ EVERY tree_value trees →
       EVERY (fun (p,e) => constant_exp e) pes) ∧
      (∀ funs trees n fvs,
       annotate_funs t funs = (trees,n,fvs) ∧ EVERY tree_value trees →
       EVERY (fun (f,x,e) => constant_exp e) funs) ∧
      (∀ es trees n fvs,
       annotate_exps t es = (trees,n,fvs) ∧ EVERY tree_value trees →
       EVERY constant_exp es) by
    exact ⟨fun t => (h t).1,fun t => (h t).2.2.2,fun t => (h t).2.1,fun t => (h t).2.2.1⟩
  intro t
  apply annotate_exp.mutual_induct t
  · rintro l _ _ _ ⟨he,h⟩
    rw [annotate_exp] at he
    cases he
    exact fun _ l _ _ _ _ => l _
  · rintro c es a n u ha i _ _ _ ⟨he,h⟩
    rw [annotate_exp, ha] at he
    cases he
    have hs := i _ _ _ ⟨ha,h⟩
    intro P l f c d g
    apply c
    clear i ha h
    induction es with
    | nil => trivial
    | cons x xs ih => exact ⟨hs.1 P l f c d g,ih hs.2⟩
  · rintro f e a n u ha i _ _ _ ⟨he,h⟩
    rw [annotate_exp, ha] at he
    cases he
    exact fun _ _ f _ _ _ => f _ _
  · rintro fs e a n u ha b m v hb i j _ _ _ ⟨he,h⟩
    rw [annotate_exp, ha, hb] at he
    cases he
    cases h
  · rintro id s n _ _ _ _ ⟨he,h⟩
    cases id <;> simp only [annotate_exp,Prod.mk.injEq] at he <;>
      rw [← he.1] at h <;> cases h
  · rintro o es a n u ha i _ _ _ ⟨he,h⟩
    rw [annotate_exp, ha] at he
    cases he
    cases h
  · rintro l e d a n u ha b m v hb i j _ _ _ ⟨he,h⟩
    rw [annotate_exp, ha, hb] at he
    cases he
    cases h
  · rintro e d g a n u ha b m v hb c k w hc i j r _ _ _ ⟨he,h⟩
    rw [annotate_exp, ha, hb, hc] at he
    cases he
    cases h
  · rintro o e d a n u ha b m v hb i j _ _ _ ⟨he,h⟩
    rw [annotate_exp, ha, hb] at he
    cases he
    cases h
  · rintro e a n u ha i _ _ _ ⟨he,h⟩
    rw [annotate_exp, ha] at he
    cases he
    cases h
  · rintro e ps a n u ha b m v hb i j _ _ _ ⟨he,h⟩
    rw [annotate_exp, ha, hb] at he
    cases he
    cases h
  · rintro e ps a n u ha b m v hb i j _ _ _ ⟨he,h⟩
    rw [annotate_exp, ha, hb] at he
    cases he
    cases h
  · rintro e d i _ _ _ ⟨he,h⟩
    rw [annotate_exp] at he
    exact fun P l f c d g => d _ _ (i _ _ _ ⟨he,h⟩ P l f c d g)
  · rintro e d i _ _ _ ⟨he,h⟩
    rw [annotate_exp] at he
    exact fun P l f c d g => g _ _ (i _ _ _ ⟨he,h⟩ P l f c d g)
  · rintro e sa a n u ha i _ _ _ ⟨he,h⟩
    rw [annotate_exp, ha] at he
    cases he
    cases h
  · rintro p e _ _ _ ⟨he,h⟩
    rw [annotate_exp] at he
    cases he
    cases h
  · rintro _ _ _ ⟨he,h⟩
    rw [annotate_pes] at he
    cases he
    trivial
  · rintro p e ps a n u ha b m v hb i j _ _ _ ⟨he,h⟩
    rw [annotate_pes, ha, hb] at he
    cases he
    exact ⟨i _ _ _ ⟨ha,h.1⟩,j _ _ _ ⟨hb,h.2⟩⟩
  · rintro _ _ _ ⟨he,h⟩
    rw [annotate_exps] at he
    cases he
    trivial
  · rintro e a n u ha i _ _ _ ⟨he,h⟩
    rw [annotate_exps, ha] at he
    simp only [if_true] at he
    cases he
    exact ⟨i _ _ _ ⟨ha,h.1⟩,True.intro⟩
  · rintro e es a n u ha hn b m v hb i j _ _ _ ⟨he,h⟩
    simp only [annotate_exps, ha, if_neg hn, hb] at he
    cases he
    exact ⟨i _ _ _ ⟨ha,h.1⟩,j _ _ _ ⟨hb,h.2⟩⟩
  · rintro _ _ _ ⟨he,h⟩
    rw [annotate_funs] at he
    cases he
    trivial
  · rintro f y e fs a n u ha b m v hb i j _ _ _ ⟨he,h⟩
    rw [annotate_funs, ha, hb] at he
    cases he
    exact ⟨i _ _ _ ⟨ha,h.1⟩,j _ _ _ ⟨hb,h.2⟩⟩

/- HOL4: evaluate s env [e] = (s,Rval [v]) ∧ check_exp_constructors env.c e ⇒
  evaluate_decs s env [Dlet NoLocs (Pvar x) e] =
    (s,Rval <|v := alist_to_ns [(x,v)]; c := nsEmpty|>) -/
theorem evaluate_value_binding (s : evalSem.state φ) (env : EnvV) (e : exp) (value : v) (x : varN) :
  evaluate s env [e] = (s,Rval [value]) ∧ check_exp_constructors env.c e →
  evaluate_decs s env [Dlet NoLocs (Pvar x) e] =
    (s,Rval { v := alist_to_ns [(x,value)], c := nsEmpty }) := by
  rintro ⟨he,hc⟩
  rw [evaluate_decs]
  simp [pat_bindings, ALL_DISTINCT, he, hc, HD, pmatch]

/- HOL4: x ≠ y ⇒ rename_var (fdomsub ren x) (Short y) = rename_var ren (Short y) -/
theorem rename_var_shadow_other : x ≠ y → rename_var (fdomsub ren x) (Short y) = rename_var ren (Short y) := by
  intro h
  simp [rename_var, fdomsub, DRESTRICT, FLOOKUP, COMPL, INSERT, EMPTY, Ne.symm h]

/- HOL4: lift_env_rel R fvs ren env env' ∧
  (∀x. id = Short x ⇒ x ∈ FDOM fvs) ⇒
  OPTREL R (nsLookup env.v id) (nsLookup env'.v (rename_var ren id)) -/
theorem lift_env_rel_lookup : lift_env_rel R fvs ren env env' ∧
  (∀ x, i = Short x → x ∈ FDOM fvs) →
  OPTREL R (nsLookup env.v i) (nsLookup env'.v (rename_var ren i)) := by
  rintro ⟨hr, hf⟩
  cases i with
  | Short x => exact hr.2.2 x (hf x rfl)
  | Long m x => exact hr.2.1 m x

/- HOL4: lift_env_rel R (fdomsub fvs x) ren env env' ∧ R v v' ∧
  (∀z. z ∈ FDOM fvs ∧ z ≠ x ⇒ rename_var ren (Short z) ≠ (Short x:(mlstring,mlstring) id)) ⇒
  lift_env_rel R fvs (fdomsub ren x)
    (env with v := nsBind x v env.v)
    (env' with v := nsBind x v' env'.v) -/
theorem lift_env_rel_bind {α : Type} (R : v → α → Prop) (fvs : Names) (ren : Ren)
    (env : EnvV) (env' : sem_env α) (x : varN) (value : v) (value' : α) :
    lift_env_rel R (fdomsub fvs x) ren env env' ∧ R value value' ∧
  (∀ z, FDOM fvs z ∧ z ≠ x → rename_var ren (Short z) ≠ Short x) →
  lift_env_rel R fvs (fdomsub ren x)
    {env with v := nsBind x value env.v}
    {env' with v := nsBind x value' env'.v} := by
  rcases env with ⟨⟨xs,ms⟩,c⟩
  rcases env' with ⟨⟨ys,ns⟩,d⟩
  rintro ⟨⟨hc,hl,hs⟩,hv,hn⟩
  refine ⟨hc,fun m i => hl m i,?_⟩
  intro z hz
  by_cases he : x = z
  · subst z
    rw [rename_var_shadow]
    simp [nsLookup,nsBind,ALOOKUP,OPTREL,hv]
  rw [rename_var_shadow_other he]
  have ha := hn z ⟨hz,Ne.symm he⟩
  have hb : FDOM (fdomsub fvs x) z := by
    simpa [FDOM,fdomsub,DRESTRICT,COMPL,INSERT,EMPTY,Ne.symm he] using hz
  specialize hs z hb
  unfold rename_var at ha hs ⊢
  simp only [ne_eq,«namespace».id.Short.injEq] at ha
  simpa [nsLookup,nsBind,ALOOKUP,he,Ne.symm ha] using hs

/- HOL4: lift_state_extends st st -/
theorem lift_state_extends_refl : lift_state_extends st st := by
  refine ⟨Nat.le_refl _, ?_, ⟨[], ?_⟩⟩
  · exact fun _ h => h
  · simp

/- HOL4: lift_state_extends st st1 ∧ lift_state_extends st1 st2 ⇒
  lift_state_extends st st2 -/
theorem lift_state_extends_trans : lift_state_extends st st1 ∧ lift_state_extends st1 st2 →
  lift_state_extends st st2 := by
  intro h
  rcases st with ⟨n, ds, used⟩
  rcases st1 with ⟨n1, ds1, used1⟩
  rcases st2 with ⟨n2, ds2, used2⟩
  simp only [lift_state_extends] at h ⊢
  rcases h with ⟨⟨h₁, d₁, extra₁, he₁⟩, ⟨h₂, d₂, extra₂, he₂⟩⟩
  refine ⟨Nat.le_trans h₁ h₂, fun x hx => d₂ x (d₁ x hx),
    ⟨extra₂ ++ extra₁, ?_⟩⟩
  rw [he₂, he₁]
  simp [List.append_assoc]

/- HOL4: choose_name bound x st = (y,st1) ⇒ lift_state_extends st st1 -/
theorem choose_name_extends : choose_name bound x st = (y,st1) → lift_state_extends st st1 := by
  rcases st with ⟨n, ds, used⟩
  simp only [choose_name]
  split
  · intro h
    cases h
    exact ⟨Nat.le_refl _, Aux.M8PartA.update_domain _ _ _, ⟨[], rfl⟩⟩
  · intro h
    cases h
    exact ⟨Nat.le_succ _, fun z hz =>
      Aux.M8PartA.update_domain _ _ _ z (Aux.M8PartA.update_domain _ _ _ z hz),
      ⟨[], rfl⟩⟩

/- HOL4: ∀xs bound st ys st1.
    choose_names bound xs st = (ys,st1) ⇒ lift_state_extends st st1 -/
theorem choose_names_extends : ∀ xs bound st ys st1,
    choose_names bound xs st = (ys,st1) → lift_state_extends st st1 := by
  intro xs
  induction xs with
  | nil =>
      intro bound st ys st1 h
      cases h
      exact lift_state_extends_refl
  | cons x xs ih =>
      intro bound st ys st1 h
      cases hc : choose_name bound x st with
      | mk y middle =>
          cases hs : choose_names bound xs middle with
          | mk tail final =>
              simp only [choose_names, hc, hs, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              exact lift_state_extends_trans ⟨choose_name_extends hc, ih _ _ _ _ hs⟩

/- HOL4: lift_state_extends st (emit_dec d st) -/
theorem emit_dec_extends : lift_state_extends st (emit_dec d st) := by
  refine ⟨Nat.le_refl _, fun _ h => h, ⟨[d], ?_⟩⟩
  rfl

/- HOL4: emit_value e st = (e1,st1) ⇒ lift_state_extends st st1 -/
theorem emit_value_extends : emit_value e st = (e1,st1) → lift_state_extends st st1 := by
  rcases st with ⟨n, ds, used⟩
  intro h
  cases h
  exact ⟨Nat.le_succ _, Aux.M8PartA.update_domain _ _ _,
    ⟨[Dlet NoLocs (Pvar (make_name n)) e], rfl⟩⟩

/- HOL4: (∀mode bound ren st tree e st1.
    lift_exp mode bound ren st tree = (e,st1) ⇒ lift_state_extends st st1) ∧
  (∀mode bound ren st tree e st1.
    lower_exp mode bound ren st tree = (e,st1) ⇒ lift_state_extends st st1) ∧
  (∀mode bound ren st trees es st1.
    lift_exps mode bound ren st trees = (es,st1) ⇒ lift_state_extends st st1) ∧
  (∀mode bound ren st ps trees pes st1.
    lift_pes mode bound ren st ps trees = (pes,st1) ⇒ lift_state_extends st st1) ∧
  (∀bound ren st fs trees funs st1.
    lift_funs bound ren st fs trees = (funs,st1) ⇒ lift_state_extends st st1) -/
theorem lift_exp_state_extends : (∀ mode bound ren st tree e st1,
    lift_exp mode bound ren st tree = (e,st1) → lift_state_extends st st1) ∧
  (∀ mode bound ren st tree e st1,
    lower_exp mode bound ren st tree = (e,st1) → lift_state_extends st st1) ∧
  (∀ mode bound ren st trees es st1,
    lift_exps mode bound ren st trees = (es,st1) → lift_state_extends st st1) ∧
  (∀ mode bound ren st ps trees pes st1,
    lift_pes mode bound ren st ps trees = (pes,st1) → lift_state_extends st st1) ∧
  (∀ bound ren st fs trees funs st1,
    lift_funs bound ren st fs trees = (funs,st1) → lift_state_extends st st1) := by
  suffices h : (∀ mode bound ren st tree e st1,
      lift_exp mode bound ren st tree = (e,st1) → lift_state_extends st st1) ∧
      (∀ mode bound ren st tree e st1,
      lower_exp mode bound ren st tree = (e,st1) → lift_state_extends st st1) ∧
      (∀ mode bound ren st ps trees pes st1,
      lift_pes mode bound ren st ps trees = (pes,st1) → lift_state_extends st st1) ∧
      (∀ bound ren st fs trees funs st1,
      lift_funs bound ren st fs trees = (funs,st1) → lift_state_extends st st1) ∧
      (∀ mode bound ren st trees es st1,
      lift_exps mode bound ren st trees = (es,st1) → lift_state_extends st st1) by
    exact ⟨h.1,h.2.1,h.2.2.2.2,h.2.2.1,h.2.2.2.1⟩
  apply lift_exp.mutual_induct
  · intros
    rename_i h _ _ ha i _ _ he
    rw [lift_exp,if_pos h,ha] at he
    exact lift_state_extends_trans ⟨i _ _ ha,emit_value_extends he⟩
  · intros
    rename_i h i _ _ he
    rw [lift_exp,if_neg h] at he
    exact i _ _ he
  · intros
    rename_i ha i _ _ he
    simp only [lower_exp,ha,Prod.mk.injEq] at he
    rw [← he.2]
    exact i _ _ ha
  · intros
    rename_i ha i j _ _ he
    simp +zetaDelta only [dite_eq_ite] at ha
    simp only [lower_exp,ha,Prod.mk.injEq] at he
    rw [← he.2]
    split at ha
    · exact i _ _ ha
    · exact j _ _ ha
  · intros
    rename_i h _ _ ha _ _ _ _ hb i j _ _ he
    simp +zetaDelta only [List.map_subtype,List.unattach_attach] at ha hb i j
    simp only [lower_exp,if_pos h,ha,hb] at he
    exact lift_state_extends_trans ⟨choose_names_extends _ _ _ _ _ ha,
      lift_state_extends_trans ⟨i _ _ hb,lift_state_extends_trans ⟨emit_dec_extends,j _ _ he⟩⟩⟩
  · intros
    rename_i h _ _ _ _ ha _ _ hb i j _ _ he
    simp +zetaDelta only [List.map_subtype,List.unattach_attach] at ha hb i j
    simp only [lower_exp,if_neg h,ha,hb,Prod.mk.injEq] at he
    rw [← he.2]
    exact lift_state_extends_trans ⟨i _ _ ha,j _ _ hb⟩
  · intros
    rename_i he
    rw [lower_exp] at he
    cases he
    exact lift_state_extends_refl
  · intros
    rename_i ha i _ _ he
    simp only [dite_eq_ite] at ha i
    simp only [lower_exp,ha,Prod.mk.injEq] at he
    rw [← he.2]
    exact i _ _ ha
  · intros
    rename_i ha _ _ hb i j _ _ he
    simp only [lower_exp,ha,hb,Prod.mk.injEq] at he
    rw [← he.2]
    exact lift_state_extends_trans ⟨i _ _ ha,j _ _ hb⟩
  · intros
    rename_i ha _ _ hb _ _ hc i j k _ _ he
    simp only [lower_exp,ha,hb,hc,Prod.mk.injEq] at he
    rw [← he.2]
    exact lift_state_extends_trans ⟨i _ _ ha,lift_state_extends_trans ⟨j _ _ hb,k _ _ hc⟩⟩
  · intros
    rename_i h _ _ ha _ _ hb i j _ _ he
    simp only [lower_exp,if_pos h,ha,hb] at he
    exact lift_state_extends_trans ⟨i _ _ ha,lift_state_extends_trans
      ⟨choose_name_extends hb,lift_state_extends_trans ⟨emit_dec_extends,j _ _ he⟩⟩⟩
  · intros
    rename_i h _ _ ha _ _ hb i j _ _ he
    simp only [lower_exp,if_neg h,ha,hb,Prod.mk.injEq] at he
    rw [← he.2]
    exact lift_state_extends_trans ⟨i _ _ ha,j _ _ hb⟩
  · intros
    rename_i ha _ _ hb i j _ _ he
    simp only [lower_exp,ha,hb,Prod.mk.injEq] at he
    rw [← he.2]
    exact lift_state_extends_trans ⟨i _ _ ha,j _ _ hb⟩
  · intros
    rename_i ha i _ _ he
    simp only [lower_exp,ha,Prod.mk.injEq] at he
    rw [← he.2]
    exact i _ _ ha
  · intros
    rename_i i _ _ he
    rw [lower_exp] at he
    exact i _ _ he
  · intros
    rename_i ha _ _ hb i j _ _ he
    simp only [lower_exp,ha,hb,Prod.mk.injEq] at he
    rw [← he.2]
    exact lift_state_extends_trans ⟨i _ _ ha,j _ _ hb⟩
  · intros
    rename_i ha _ _ hb i j _ _ he
    simp only [lower_exp,ha,hb,Prod.mk.injEq] at he
    rw [← he.2]
    exact lift_state_extends_trans ⟨i _ _ ha,j _ _ hb⟩
  · intros
    rename_i he
    rw [lower_exp] at he
    · cases he
      exact lift_state_extends_refl
    all_goals assumption
  · intros
    rename_i ha _ _ hb i j _ _ he
    simp +zetaDelta only at ha
    simp only [lift_pes,ha,hb,Prod.mk.injEq] at he
    rw [← he.2]
    exact lift_state_extends_trans ⟨i _ _ ha,j _ _ hb⟩
  · intros
    rename_i he
    rw [lift_pes] at he
    · cases he
      exact lift_state_extends_refl
    all_goals assumption
  · intros
    rename_i ha _ _ hb i j k _ _ he
    simp +zetaDelta only [dite_eq_ite] at ha
    simp only [lift_funs,ha,hb,Prod.mk.injEq] at he
    rw [← he.2]
    refine lift_state_extends_trans ⟨?_,k _ _ hb⟩
    split at ha
    · exact i _ _ ha
    · exact j _ _ ha
  · intros
    rename_i he
    rw [lift_funs] at he
    · cases he
      exact lift_state_extends_refl
    all_goals assumption
  · intros
    rename_i he
    rw [lift_exps] at he
    cases he
    exact lift_state_extends_refl
  · intros
    rename_i ha _ _ hb i j _ _ he
    simp only [lift_exps,ha,hb,Prod.mk.injEq] at he
    rw [← he.2]
    exact lift_state_extends_trans ⟨i _ _ ha,j _ _ hb⟩

/- HOL4: (∀mode bound ren st trees es st1.
    lift_exps mode bound ren st trees = (es,st1) ⇒ LENGTH es = LENGTH trees) ∧
  (∀mode bound ren st ps trees pes st1.
    lift_pes mode bound ren st ps trees = (pes,st1) ⇒
    LENGTH pes = MIN (LENGTH ps) (LENGTH trees)) ∧
  (∀bound ren st fs trees funs st1.
    lift_funs bound ren st fs trees = (funs,st1) ⇒
    LENGTH funs = MIN (LENGTH fs) (LENGTH trees)) -/
theorem lift_output_lengths : (∀ mode bound ren st trees es st1,
    lift_exps mode bound ren st trees = (es,st1) → LENGTH es = LENGTH trees) ∧
  (∀ mode bound ren st ps trees pes st1,
    lift_pes mode bound ren st ps trees = (pes,st1) →
    LENGTH pes = MIN (LENGTH ps) (LENGTH trees)) ∧
  (∀ bound ren st fs trees funs st1,
    lift_funs bound ren st fs trees = (funs,st1) →
    LENGTH funs = MIN (LENGTH fs) (LENGTH trees)) := by
  refine ⟨?_,?_,?_⟩
  · intro mode b r st ts
    induction ts generalizing st with
    | nil =>
      intro es u h
      rw [lift_exps] at h; cases h; rfl
    | cons a ts ih =>
      intro es u h
      rw [lift_exps] at h
      simp only at h
      generalize hstep : lift_exp _ _ _ _ a = z at h
      rcases z with ⟨e,t⟩
      obtain ⟨ys,w,hw⟩ : ∃ ys w, lift_exps mode b r t ts = (ys,w) := ⟨_,_,rfl⟩
      simp only [hw,Prod.mk.injEq] at h
      rw [← h.1]
      exact congrArg Nat.succ (ih t _ _ hw)
  · intro mode b r st ps ts
    induction ts generalizing st ps with
    | nil =>
      intro es u h
      cases ps <;> simp [lift_pes, MIN] at h ⊢ <;> simp [← h.1]
    | cons a ts ih =>
      intro es u h
      cases ps with
      | nil => simp [lift_pes,MIN] at h ⊢; simp [← h.1]
      | cons p ps =>
        rw [lift_pes] at h
        simp only at h
        generalize hstep : lift_exp _ _ _ _ a = z at h
        rcases z with ⟨e,t⟩
        obtain ⟨ys,w,hw⟩ : ∃ ys w, lift_pes mode b r t ps ts = (ys,w) := ⟨_,_,rfl⟩
        simp only [hw,Prod.mk.injEq] at h
        rw [← h.1]
        have hl := ih t ps _ _ hw
        simp only [LENGTH,List.length_cons,MIN] at *
        split at hl <;> split <;> omega
  · intro b r st ps ts
    induction ts generalizing st ps with
    | nil =>
      intro es u h
      cases ps <;> simp [lift_funs, MIN] at h ⊢ <;> simp [← h.1]
    | cons a ts ih =>
      intro es u h
      cases ps with
      | nil => simp [lift_funs,MIN] at h ⊢; simp [← h.1]
      | cons p ps =>
        rcases p with ⟨name,x⟩
        rw [lift_funs] at h
        simp only at h
        generalize hstep : (if is_Fun (tree_exp a) then _ else _) = z at h
        rcases z with ⟨e,t⟩
        obtain ⟨ys,w,hw⟩ : ∃ ys w, lift_funs b r t ps ts = (ys,w) := ⟨_,_,rfl⟩
        simp only [hw,Prod.mk.injEq] at h
        rw [← h.1]
        have hl := ih t ps _ _ hw
        simp only [LENGTH,List.length_cons,MIN] at *
        split at hl <;> split <;> omega

/- HOL4: tree_constructors c (Lift e fvs value children) ⇔
  check_exp_constructors c e ∧ EVERY (tree_constructors c) children ∧
  (∀cn es. e = Con cn es ⇒ do_con_check c cn (LENGTH children)) -/
theorem tree_constructors_Lift : tree_constructors c (Lift e fvs value children) ↔
  check_exp_constructors c e ∧ EVERY (tree_constructors c) children ∧
  (∀ cn es, e = Con cn es → do_con_check c cn (LENGTH children)) := by
  let Q := tree_constructors c
  let P : lift_tree → Prop := fun
    | Lift a _ _ xs => check_exp_constructors c a ∧ EVERY Q xs ∧
        ∀ cn es, a = Con cn es → do_con_check c cn xs.length
  have mapP : ∀ (R S : lift_tree → Prop), (∀ a, R a → S a) →
      ∀ xs, EVERY R xs → EVERY S xs := by
    intro R S h xs
    induction xs with
    | nil => intro; trivial
    | cons x xs ih => exact fun hx => ⟨h _ hx.1,ih hx.2⟩
  have back : ∀ a, P a → Q a := by
    rintro ⟨a,f,b,xs⟩ h R hr
    exact hr _ _ _ _ ⟨h.1,mapP Q R (fun _ hh => hh R hr) xs h.2.1,h.2.2⟩
  constructor
  · intro h
    exact h P (fun _ _ _ xs hh => ⟨hh.1,mapP P Q back xs hh.2.1,hh.2.2⟩)
  · exact back (Lift e fvs value children)

/- HOL4: (∀t e tree n fvs c.
    annotate_exp t e = (tree,n,fvs) ∧ check_exp_constructors c e ⇒
    tree_constructors c tree) ∧
  (∀t es trees n fvs c.
    annotate_exps t es = (trees,n,fvs) ∧ EVERY (check_exp_constructors c) es ⇒
    EVERY (tree_constructors c) trees) ∧
  (∀t pes trees n fvs c.
    annotate_pes t pes = (trees,n,fvs) ∧
    EVERY (λ(p,e). check_exp_constructors c e) pes ⇒
    EVERY (tree_constructors c) trees) ∧
  (∀t funs trees n fvs c.
    annotate_funs t funs = (trees,n,fvs) ∧
    EVERY (λ(f,x,e). check_exp_constructors c e) funs ⇒
    EVERY (tree_constructors c) trees) -/
theorem annotate_constructors : (∀ t e tree n fvs c,
    annotate_exp t e = (tree,n,fvs) ∧ check_exp_constructors c e →
    tree_constructors c tree) ∧
  (∀ t es trees n fvs c,
    annotate_exps t es = (trees,n,fvs) ∧ EVERY (check_exp_constructors c) es →
    EVERY (tree_constructors c) trees) ∧
  (∀ t pes trees n fvs c,
    annotate_pes t pes = (trees,n,fvs) ∧
    EVERY (fun (p,e) => check_exp_constructors c e) pes →
    EVERY (tree_constructors c) trees) ∧
  (∀ t funs trees n fvs c,
    annotate_funs t funs = (trees,n,fvs) ∧
    EVERY (fun (f,x,e) => check_exp_constructors c e) funs →
    EVERY (tree_constructors c) trees) := by
  suffices h : ∀ t, (∀ e tree n fvs c,
      annotate_exp t e = (tree,n,fvs) ∧ check_exp_constructors c e →
      tree_constructors c tree) ∧
      (∀ pes trees n fvs c,
      annotate_pes t pes = (trees,n,fvs) ∧
      EVERY (fun (p,e) => check_exp_constructors c e) pes →
      EVERY (tree_constructors c) trees) ∧
      (∀ funs trees n fvs c,
      annotate_funs t funs = (trees,n,fvs) ∧
      EVERY (fun (f,x,e) => check_exp_constructors c e) funs →
      EVERY (tree_constructors c) trees) ∧
      (∀ es trees n fvs c,
      annotate_exps t es = (trees,n,fvs) ∧ EVERY (check_exp_constructors c) es →
      EVERY (tree_constructors c) trees) by
    exact ⟨fun t => (h t).1,fun t => (h t).2.2.2,fun t => (h t).2.1,fun t => (h t).2.2.1⟩
  intro t
  apply annotate_exp.mutual_induct t
  · rintro l _ _ _ env ⟨he,h⟩
    rw [annotate_exp] at he
    cases he
    rw [tree_constructors_Lift]
    refine ⟨h,?_,by intros; contradiction⟩
    trivial
  · rintro c es a n u ha i _ _ _ env ⟨he,h⟩
    rw [annotate_exp, ha] at he
    cases he
    rw [tree_constructors_Lift]
    refine ⟨h,?_,?_⟩
    · rw [check_exp_constructors] at h
      exact i _ _ _ _ ⟨ha,h.2⟩
    · intro cn args hh
      cases hh
      rw [annotate_LENGTH.1 _ _ _ _ _ ha]
      rw [check_exp_constructors] at h
      exact h.1
  · rintro f e a n u ha i _ _ _ env ⟨he,h⟩
    rw [annotate_exp, ha] at he
    cases he
    rw [tree_constructors_Lift]
    refine ⟨h,?_,by intros; contradiction⟩
    rw [check_exp_constructors] at h
    exact ⟨i _ _ _ _ ⟨ha,h⟩,True.intro⟩
  · rintro fs e a n u ha b m v hb i j _ _ _ env ⟨he,h⟩
    rw [annotate_exp, ha, hb] at he
    cases he
    rw [tree_constructors_Lift]
    refine ⟨h,?_,by intros; contradiction⟩
    rw [check_exp_constructors] at h
    exact ⟨j _ _ _ _ ⟨hb,h.2⟩,i _ _ _ _ ⟨ha,h.1⟩⟩
  · rintro id s n h _ _ _ env ⟨he,h⟩
    cases id <;> simp only [annotate_exp,Prod.mk.injEq] at he <;>
      rw [← he.1,tree_constructors_Lift] <;> exact ⟨h,True.intro,by intros; contradiction⟩
  · rintro o es a n u ha i _ _ _ env ⟨he,h⟩
    rw [annotate_exp, ha] at he
    cases he
    rw [tree_constructors_Lift]
    refine ⟨h,?_,by intros; contradiction⟩
    rw [check_exp_constructors] at h
    exact i _ _ _ _ ⟨ha,h⟩
  · rintro l e d a n u ha b m v hb i j _ _ _ env ⟨he,h⟩
    rw [annotate_exp, ha, hb] at he
    cases he
    rw [tree_constructors_Lift]
    refine ⟨h,?_,by intros; contradiction⟩
    rw [check_exp_constructors] at h
    exact ⟨i _ _ _ _ ⟨ha,h.1⟩,j _ _ _ _ ⟨hb,h.2⟩,True.intro⟩
  · rintro e d g a n u ha b m v hb c k w hc i j r _ _ _ env ⟨he,h⟩
    rw [annotate_exp, ha, hb, hc] at he
    cases he
    rw [tree_constructors_Lift]
    refine ⟨h,?_,by intros; contradiction⟩
    rw [check_exp_constructors] at h
    exact ⟨i _ _ _ _ ⟨ha,h.1⟩,j _ _ _ _ ⟨hb,h.2.1⟩,r _ _ _ _ ⟨hc,h.2.2⟩,True.intro⟩
  · rintro o e d a n u ha b m v hb i j _ _ _ env ⟨he,h⟩
    rw [annotate_exp, ha, hb] at he
    cases he
    rw [tree_constructors_Lift]
    refine ⟨h,?_,by intros; contradiction⟩
    rw [check_exp_constructors] at h
    exact ⟨i _ _ _ _ ⟨ha,h.1⟩,j _ _ _ _ ⟨hb,h.2⟩,True.intro⟩
  · rintro e a n u ha i _ _ _ env ⟨he,h⟩
    rw [annotate_exp, ha] at he
    cases he
    rw [tree_constructors_Lift]
    refine ⟨h,?_,by intros; contradiction⟩
    rw [check_exp_constructors] at h
    exact ⟨i _ _ _ _ ⟨ha,h⟩,True.intro⟩
  · rintro e ps a n u ha b m v hb i j _ _ _ env ⟨he,h⟩
    rw [annotate_exp, ha, hb] at he
    cases he
    rw [tree_constructors_Lift]
    refine ⟨h,?_,by intros; contradiction⟩
    rw [check_exp_constructors] at h
    exact ⟨i _ _ _ _ ⟨ha,h.1⟩,j _ _ _ _ ⟨hb,h.2⟩⟩
  · rintro e ps a n u ha b m v hb i j _ _ _ env ⟨he,h⟩
    rw [annotate_exp, ha, hb] at he
    cases he
    rw [tree_constructors_Lift]
    refine ⟨h,?_,by intros; contradiction⟩
    rw [check_exp_constructors] at h
    exact ⟨i _ _ _ _ ⟨ha,h.1⟩,j _ _ _ _ ⟨hb,h.2⟩⟩
  · rintro e d i _ _ _ env ⟨he,h⟩
    rw [annotate_exp] at he
    rw [check_exp_constructors] at h
    exact i _ _ _ _ ⟨he,h⟩
  · rintro e d i _ _ _ env ⟨he,h⟩
    rw [annotate_exp] at he
    rw [check_exp_constructors] at h
    exact i _ _ _ _ ⟨he,h⟩
  · rintro e sa a n u ha i _ _ _ env ⟨he,h⟩
    rw [annotate_exp, ha] at he
    cases he
    rw [tree_constructors_Lift]
    refine ⟨h,?_,by intros; contradiction⟩
    rw [check_exp_constructors] at h
    exact ⟨i _ _ _ _ ⟨ha,h⟩,True.intro⟩
  · rintro p e _ _ _ env ⟨he,h⟩
    rw [annotate_exp] at he
    cases he
    rw [tree_constructors_Lift]
    refine ⟨h,?_,by intros; contradiction⟩
    trivial
  · rintro _ _ _ env ⟨he,h⟩
    rw [annotate_pes] at he
    cases he
    trivial
  · rintro p e ps a n u ha b m v hb i j _ _ _ env ⟨he,h⟩
    rw [annotate_pes, ha, hb] at he
    cases he
    exact ⟨i _ _ _ _ ⟨ha,h.1⟩,j _ _ _ _ ⟨hb,h.2⟩⟩
  · rintro _ _ _ env ⟨he,h⟩
    rw [annotate_exps] at he
    cases he
    trivial
  · rintro e a n u ha i _ _ _ env ⟨he,h⟩
    rw [annotate_exps, ha] at he
    simp only [if_true] at he
    cases he
    exact ⟨i _ _ _ _ ⟨ha,h.1⟩,True.intro⟩
  · rintro e es a n u ha hn b m v hb i j _ _ _ env ⟨he,h⟩
    simp only [annotate_exps, ha, if_neg hn, hb] at he
    cases he
    exact ⟨i _ _ _ _ ⟨ha,h.1⟩,j _ _ _ _ ⟨hb,h.2⟩⟩
  · rintro _ _ _ env ⟨he,h⟩
    rw [annotate_funs] at he
    cases he
    trivial
  · rintro f y e fs a n u ha b m v hb i j _ _ _ env ⟨he,h⟩
    rw [annotate_funs, ha, hb] at he
    cases he
    exact ⟨i _ _ _ _ ⟨ha,h.1⟩,j _ _ _ _ ⟨hb,h.2⟩⟩

/- HOL4: emit_value e st = (e1,st1) ⇒ check_exp_constructors c e1 -/
theorem emit_value_constructors : emit_value e st = (e1,st1) → check_exp_constructors c e1 := by
  rcases st with ⟨n, ds, used⟩
  intro h
  cases h
  simp [check_exp_constructors]

/- HOL4: (∀mode bound ren st tree e st1 c.
    lift_exp mode bound ren st tree = (e,st1) ∧ tree_constructors c tree ⇒
    check_exp_constructors c e) ∧
  (∀mode bound ren st tree e st1 c.
    lower_exp mode bound ren st tree = (e,st1) ∧ tree_constructors c tree ⇒
    check_exp_constructors c e) ∧
  (∀mode bound ren st trees es st1 c.
    lift_exps mode bound ren st trees = (es,st1) ∧
    EVERY (tree_constructors c) trees ⇒ EVERY (check_exp_constructors c) es) ∧
  (∀mode bound ren st ps trees pes st1 c.
    lift_pes mode bound ren st ps trees = (pes,st1) ∧
    EVERY (tree_constructors c) trees ⇒
    EVERY (λ(p,e). check_exp_constructors c e) pes) ∧
  (∀bound ren st fs trees funs st1 c.
    lift_funs bound ren st fs trees = (funs,st1) ∧
    EVERY (tree_constructors c) trees ⇒
    EVERY (λ(f,x,e). check_exp_constructors c e) funs) -/
theorem lift_exp_constructors : (∀ mode bound ren st tree e st1 c,
    lift_exp mode bound ren st tree = (e,st1) ∧ tree_constructors c tree →
    check_exp_constructors c e) ∧
  (∀ mode bound ren st tree e st1 c,
    lower_exp mode bound ren st tree = (e,st1) ∧ tree_constructors c tree →
    check_exp_constructors c e) ∧
  (∀ mode bound ren st trees es st1 c,
    lift_exps mode bound ren st trees = (es,st1) ∧
    EVERY (tree_constructors c) trees → EVERY (check_exp_constructors c) es) ∧
  (∀ mode bound ren st ps trees pes st1 c,
    lift_pes mode bound ren st ps trees = (pes,st1) ∧
    EVERY (tree_constructors c) trees →
    EVERY (fun (p,e) => check_exp_constructors c e) pes) ∧
  (∀ bound ren st fs trees funs st1 c,
    lift_funs bound ren st fs trees = (funs,st1) ∧
    EVERY (tree_constructors c) trees →
    EVERY (fun (f,x,e) => check_exp_constructors c e) funs) := by
  suffices h : (∀ mode bound ren st tree e st1 c,
      lift_exp mode bound ren st tree = (e,st1) ∧ tree_constructors c tree →
      check_exp_constructors c e) ∧
      (∀ mode bound ren st tree e st1 c,
      lower_exp mode bound ren st tree = (e,st1) ∧ tree_constructors c tree →
      check_exp_constructors c e) ∧
      (∀ mode bound ren st ps trees pes st1 c,
      lift_pes mode bound ren st ps trees = (pes,st1) ∧
      EVERY (tree_constructors c) trees →
      EVERY (fun (p,e) => check_exp_constructors c e) pes) ∧
      (∀ bound ren st fs trees funs st1 c,
      lift_funs bound ren st fs trees = (funs,st1) ∧
      EVERY (tree_constructors c) trees →
      EVERY (fun (f,x,e) => check_exp_constructors c e) funs) ∧
      (∀ mode bound ren st trees es st1 c,
      lift_exps mode bound ren st trees = (es,st1) ∧
      EVERY (tree_constructors c) trees → EVERY (check_exp_constructors c) es) by
    exact ⟨h.1,h.2.1,h.2.2.2.2,h.2.2.1,h.2.2.2.1⟩
  apply lift_exp.mutual_induct
  · intros
    rename_i h _ _ ha i _ _ _ hex
    rcases hex with ⟨he,ht⟩
    rw [lift_exp,if_pos h,ha] at he
    exact emit_value_constructors he
  · intros
    rename_i h i _ _ _ hex
    rcases hex with ⟨he,ht⟩
    rw [lift_exp,if_neg h] at he
    exact i _ _ _ ⟨he,ht⟩
  · intros
    rename_i ha i _ _ _ hex
    rcases hex with ⟨he,ht⟩
    rw [tree_constructors_Lift] at ht
    simp only [lower_exp,ha,Prod.mk.injEq] at he
    rw [← he.1]
    rw [check_exp_constructors,lift_output_lengths.1 _ _ _ _ _ _ _ ha]
    exact ⟨ht.2.2 _ _ rfl,i _ _ _ ⟨ha,ht.2.1⟩⟩
  · intros
    rename_i ha i j _ _ _ hex
    rcases hex with ⟨he,ht⟩
    rw [tree_constructors_Lift] at ht
    simp +zetaDelta only [dite_eq_ite] at ha
    simp only [lower_exp,ha,Prod.mk.injEq] at he
    rw [← he.1]
    rw [check_exp_constructors]
    split at ha
    · exact i _ _ _ ⟨ha,ht.2.1.1⟩
    · exact j _ _ _ ⟨ha,ht.2.1.1⟩
  · intros
    rename_i h _ _ ha _ _ _ _ hb i j _ _ _ hex
    rcases hex with ⟨he,ht⟩
    rw [tree_constructors_Lift] at ht
    simp +zetaDelta only [List.map_subtype,List.unattach_attach] at ha hb i j
    simp only [lower_exp,if_pos h,ha,hb] at he
    exact j _ _ _ ⟨he,ht.2.1.1⟩
  · intros
    rename_i h _ _ _ _ ha _ _ hb i j _ _ _ hex
    rcases hex with ⟨he,ht⟩
    rw [tree_constructors_Lift] at ht
    simp +zetaDelta only [List.map_subtype,List.unattach_attach] at ha hb i j
    simp only [lower_exp,if_neg h,ha,hb,Prod.mk.injEq] at he
    rw [← he.1]
    rw [check_exp_constructors]
    exact ⟨i _ _ _ ⟨ha,ht.2.1.2⟩,j _ _ _ ⟨hb,ht.2.1.1⟩⟩
  · intros
    rename_i _ hex
    rcases hex with ⟨he,ht⟩
    rw [tree_constructors_Lift] at ht
    rw [lower_exp] at he
    cases he
    simp [check_exp_constructors]
  · intros
    rename_i ha i _ _ _ hex
    rcases hex with ⟨he,ht⟩
    rw [tree_constructors_Lift] at ht
    simp only [dite_eq_ite] at ha i
    simp only [lower_exp,ha,Prod.mk.injEq] at he
    rw [← he.1]
    rw [check_exp_constructors]
    exact i _ _ _ ⟨ha,ht.2.1⟩
  · intros
    rename_i ha _ _ hb i j _ _ _ hex
    rcases hex with ⟨he,ht⟩
    rw [tree_constructors_Lift] at ht
    simp only [lower_exp,ha,hb,Prod.mk.injEq] at he
    rw [← he.1]
    rw [check_exp_constructors]
    exact ⟨i _ _ _ ⟨ha,ht.2.1.1⟩,j _ _ _ ⟨hb,ht.2.1.2.1⟩⟩
  · intros
    rename_i ha _ _ hb _ _ hc i j k _ _ _ hex
    rcases hex with ⟨he,ht⟩
    rw [tree_constructors_Lift] at ht
    simp only [lower_exp,ha,hb,hc,Prod.mk.injEq] at he
    rw [← he.1]
    rw [check_exp_constructors]
    exact ⟨i _ _ _ ⟨ha,ht.2.1.1⟩,j _ _ _ ⟨hb,ht.2.1.2.1⟩,k _ _ _ ⟨hc,ht.2.1.2.2.1⟩⟩
  · intros
    rename_i h _ _ ha _ _ hb i j _ _ _ hex
    rcases hex with ⟨he,ht⟩
    rw [tree_constructors_Lift] at ht
    simp only [lower_exp,if_pos h,ha,hb] at he
    exact j _ _ _ ⟨he,ht.2.1.2.1⟩
  · intros
    rename_i h _ _ ha _ _ hb i j _ _ _ hex
    rcases hex with ⟨he,ht⟩
    rw [tree_constructors_Lift] at ht
    simp only [lower_exp,if_neg h,ha,hb,Prod.mk.injEq] at he
    rw [← he.1]
    rw [check_exp_constructors]
    exact ⟨i _ _ _ ⟨ha,ht.2.1.1⟩,j _ _ _ ⟨hb,ht.2.1.2.1⟩⟩
  · intros
    rename_i ha _ _ hb i j _ _ _ hex
    rcases hex with ⟨he,ht⟩
    rw [tree_constructors_Lift] at ht
    simp only [lower_exp,ha,hb,Prod.mk.injEq] at he
    rw [← he.1]
    rw [check_exp_constructors]
    exact ⟨i _ _ _ ⟨ha,ht.2.1.1⟩,j _ _ _ ⟨hb,ht.2.1.2.1⟩⟩
  · intros
    rename_i ha i _ _ _ hex
    rcases hex with ⟨he,ht⟩
    rw [tree_constructors_Lift] at ht
    simp only [lower_exp,ha,Prod.mk.injEq] at he
    rw [← he.1]
    rw [check_exp_constructors]
    exact i _ _ _ ⟨ha,ht.2.1.1⟩
  · intros
    rename_i i _ _ _ hex
    rcases hex with ⟨he,ht⟩
    rw [tree_constructors_Lift] at ht
    rw [lower_exp] at he
    exact i _ _ _ ⟨he,ht.2.1.1⟩
  · intros
    rename_i ha _ _ hb i j _ _ _ hex
    rcases hex with ⟨he,ht⟩
    rw [tree_constructors_Lift] at ht
    simp only [lower_exp,ha,hb,Prod.mk.injEq] at he
    rw [← he.1]
    rw [check_exp_constructors]
    exact ⟨i _ _ _ ⟨ha,ht.2.1.1⟩,j _ _ _ ⟨hb,ht.2.1.2⟩⟩
  · intros
    rename_i ha _ _ hb i j _ _ _ hex
    rcases hex with ⟨he,ht⟩
    rw [tree_constructors_Lift] at ht
    simp only [lower_exp,ha,hb,Prod.mk.injEq] at he
    rw [← he.1]
    rw [check_exp_constructors]
    exact ⟨i _ _ _ ⟨ha,ht.2.1.1⟩,j _ _ _ ⟨hb,ht.2.1.2⟩⟩
  · intros
    rename_i _ hex
    rcases hex with ⟨he,ht⟩
    rw [tree_constructors_Lift] at ht
    rw [lower_exp] at he
    · cases he
      exact ht.1
    all_goals assumption
  · intros
    rename_i ha _ _ hb i j _ _ _ hex
    rcases hex with ⟨he,ht⟩
    simp +zetaDelta only at ha
    simp only [lift_pes,ha,hb,Prod.mk.injEq] at he
    rw [← he.1]
    exact ⟨i _ _ _ ⟨ha,ht.1⟩,j _ _ _ ⟨hb,ht.2⟩⟩
  · intros
    rename_i _ hex
    rcases hex with ⟨he,ht⟩
    rw [lift_pes] at he
    · cases he
      trivial
    all_goals assumption
  · intros
    rename_i ha _ _ hb i j k _ _ _ hex
    rcases hex with ⟨he,ht⟩
    simp +zetaDelta only [dite_eq_ite] at ha
    simp only [lift_funs,ha,hb,Prod.mk.injEq] at he
    rw [← he.1]
    refine ⟨?_,k _ _ _ ⟨hb,ht.2⟩⟩
    split at ha
    · exact i _ _ _ ⟨ha,ht.1⟩
    · exact j _ _ _ ⟨ha,ht.1⟩
  · intros
    rename_i _ hex
    rcases hex with ⟨he,ht⟩
    rw [lift_funs] at he
    · cases he
      trivial
    all_goals assumption
  · intros
    rename_i _ hex
    rcases hex with ⟨he,ht⟩
    rw [lift_exps] at he
    cases he
    trivial
  · intros
    rename_i ha _ _ hb i j _ _ _ hex
    rcases hex with ⟨he,ht⟩
    simp only [lift_exps,ha,hb,Prod.mk.injEq] at he
    rw [← he.1]
    exact ⟨i _ _ _ ⟨ha,ht.1⟩,j _ _ _ ⟨hb,ht.2⟩⟩

/- HOL4: (lift_value_rel C E (Litv l) value ⇔ value = Litv l) ∧
  (lift_value_rel C E (Loc b loc) value ⇔ value = Loc b loc) ∧
  (lift_value_rel C E (Conv stamp xs) value ⇔
    ∃ys. value = Conv stamp ys ∧ LIST_REL (lift_value_rel C E) xs ys) ∧
  (lift_value_rel C E (Vectorv xs) value ⇔
    ∃ys. value = Vectorv ys ∧ LIST_REL (lift_value_rel C E) xs ys) ∧
  (lift_value_rel C E (Closure env x e) value ⇔
    ∃env' x' e'. value = Closure env' x' e' ∧
      C (Closure env x e) (Closure env' x' e')) ∧
  (lift_value_rel C E (Recclosure env funs f) value ⇔
    ∃env' funs' f'. value = Recclosure env' funs' f' ∧
      C (Recclosure env funs f) (Recclosure env' funs' f')) ∧
  (lift_value_rel C E (Env env id) value ⇔
    ∃env'. value = Env env' id ∧ E env env') -/
theorem lift_value_rel_cases_l :
  (∀ (C : VR) (E : EnvV → EnvV → Prop) (l : lit) (value : v),
    lift_value_rel C E (Litv l) value ↔ value = Litv l) ∧
  (∀ (C : VR) (E : EnvV → EnvV → Prop) (b : Prop) (loc : Nat) (value : v),
    lift_value_rel C E (Loc b loc) value ↔ value = Loc b loc) ∧
  (∀ (C : VR) (E : EnvV → EnvV → Prop) (stamp : Option stamp) (xs : List v) (value : v),
    lift_value_rel C E (Conv stamp xs) value ↔
      ∃ ys, value = Conv stamp ys ∧ LIST_REL (lift_value_rel C E) xs ys) ∧
  (∀ (C : VR) (E : EnvV → EnvV → Prop) (xs : List v) (value : v),
    lift_value_rel C E (Vectorv xs) value ↔
      ∃ ys, value = Vectorv ys ∧ LIST_REL (lift_value_rel C E) xs ys) ∧
  (∀ (C : VR) (E : EnvV → EnvV → Prop) (env : EnvV) (x : varN) (e : exp) (value : v),
    lift_value_rel C E (Closure env x e) value ↔
      ∃ env' x' e', value = Closure env' x' e' ∧
        C (Closure env x e) (Closure env' x' e')) ∧
  (∀ (C : VR) (E : EnvV → EnvV → Prop) (env : EnvV) (funs : Funs) (f : varN) (value : v),
    lift_value_rel C E (Recclosure env funs f) value ↔
      ∃ env' funs' f', value = Recclosure env' funs' f' ∧
        C (Recclosure env funs f) (Recclosure env' funs' f')) ∧
  (∀ (C : VR) (E : EnvV → EnvV → Prop) (env : EnvV) (id : Nat × Nat) (value : v),
    lift_value_rel C E (Env env id) value ↔
      ∃ env', value = Env env' id ∧ E env env') := by
  have invert : ∀ (C : VR) (E : EnvV → EnvV → Prop) a b, lift_value_rel C E a b →
      match a with
      | Litv l => b = Litv l
      | Loc p n => b = Loc p n
      | Conv c xs => ∃ ys, b = Conv c ys ∧ LIST_REL (lift_value_rel C E) xs ys
      | Vectorv xs => ∃ ys, b = Vectorv ys ∧ LIST_REL (lift_value_rel C E) xs ys
      | Closure s x e => ∃ t y d, b = Closure t y d ∧ C (Closure s x e) (Closure t y d)
      | Recclosure s fs x => ∃ t gs y, b = Recclosure t gs y ∧ C (Recclosure s fs x) (Recclosure t gs y)
      | Env s i => ∃ t, b = Env t i ∧ E s t := by
    intro C E a b h
    have pack : ∀ (R : VR), (∀ x y, R x y → lift_value_rel C E x y) →
        ∀ xs ys, LIST_REL R xs ys → LIST_REL (lift_value_rel C E) xs ys := by
      intro R hr xs
      induction xs with
      | nil => intro ys hh; cases ys <;> exact hh
      | cons x xs ih =>
        rintro (_|⟨y,ys⟩) h
        · cases h
        · exact ⟨hr _ _ h.1,ih _ h.2⟩
    let Q : VR := fun a b => match a with
      | Litv l => b = Litv l
      | Loc p n => b = Loc p n
      | Conv c xs => ∃ ys, b = Conv c ys ∧ LIST_REL (lift_value_rel C E) xs ys
      | Vectorv xs => ∃ ys, b = Vectorv ys ∧ LIST_REL (lift_value_rel C E) xs ys
      | Closure s x e => ∃ t y d, b = Closure t y d ∧ C (Closure s x e) (Closure t y d)
      | Recclosure s fs x => ∃ t gs y, b = Recclosure t gs y ∧ C (Recclosure s fs x) (Recclosure t gs y)
      | Env s i => ∃ t, b = Env t i ∧ E s t
    change Q a b
    have back : ∀ x y, Q x y → lift_value_rel C E x y := by
      intro x y hq R l p c w f r e
      have mapR : ∀ xs ys, LIST_REL (lift_value_rel C E) xs ys → LIST_REL R xs ys := by
        intro xs
        induction xs with
        | nil => intro ys hh; cases ys <;> exact hh
        | cons x xs ih =>
          rintro (_|⟨y,ys⟩) hh
          · cases hh
          · exact ⟨hh.1 R l p c w f r e,ih _ hh.2⟩
      cases x <;> simp only [Q] at hq
      · subst y; exact l _
      · obtain ⟨ys,rfl,hys⟩ := hq; exact c _ _ _ (mapR _ _ hys)
      · obtain ⟨_,_,_,rfl,hf⟩ := hq; exact f _ _ _ _ _ _ hf
      · obtain ⟨_,_,_,rfl,hr⟩ := hq; exact r _ _ _ _ _ _ hr
      · subst y; exact p _ _
      · obtain ⟨ys,rfl,hys⟩ := hq; exact w _ _ (mapR _ _ hys)
      · obtain ⟨_,rfl,he⟩ := hq; exact e _ _ _ he
    exact h Q (fun _ => rfl) (fun _ _ => rfl)
      (fun _ _ ys hs => ⟨ys,rfl,pack Q back _ _ hs⟩)
      (fun _ ys hs => ⟨ys,rfl,pack Q back _ _ hs⟩)
      (fun _ _ _ t y d hc => ⟨t,y,d,rfl,hc⟩)
      (fun _ _ _ t gs y hc => ⟨t,gs,y,rfl,hc⟩)
      (fun _ t _ he => ⟨t,rfl,he⟩)
  have mapR : ∀ (C : VR) (E : EnvV → EnvV → Prop) (R : VR),
      (∀ x y, lift_value_rel C E x y → R x y) →
      ∀ xs ys, LIST_REL (lift_value_rel C E) xs ys → LIST_REL R xs ys := by
    intro C E R h xs
    induction xs with
    | nil => intro ys hh; cases ys <;> exact hh
    | cons x xs ih =>
      rintro (_|⟨y,ys⟩) hh
      · cases hh
      · exact ⟨h _ _ hh.1,ih _ hh.2⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro C E l y
    refine ⟨invert _ _ _ _,?_⟩
    rintro rfl R hl hp hc hw hf hr he
    exact hl _
  · intro C E p i y
    refine ⟨invert _ _ _ _,?_⟩
    rintro rfl R hl hp hc hw hf hr he
    exact hp _ _
  · intro C E c xs y
    refine ⟨invert _ _ _ _,?_⟩
    rintro ⟨_,rfl,h⟩ R hl hp hc hw hf hr he
    exact hc _ _ _ (mapR _ _ R (fun _ _ h => h R hl hp hc hw hf hr he) _ _ h)
  · intro C E xs y
    refine ⟨invert _ _ _ _,?_⟩
    rintro ⟨_,rfl,h⟩ R hl hp hc hw hf hr he
    exact hw _ _ (mapR _ _ R (fun _ _ h => h R hl hp hc hw hf hr he) _ _ h)
  · intro C E s x b y
    refine ⟨invert _ _ _ _,?_⟩
    rintro ⟨_,_,_,rfl,h⟩ R hl hp hc hw hf hr he
    exact hf _ _ _ _ _ _ h
  · intro C E s fs x y
    refine ⟨invert _ _ _ _,?_⟩
    rintro ⟨_,_,_,rfl,h⟩ R hl hp hc hw hf hr he
    exact hr _ _ _ _ _ _ h
  · intro C E s i y
    refine ⟨invert _ _ _ _,?_⟩
    rintro ⟨_,rfl,h⟩ R hl hp hc hw hf hr he
    exact he _ _ _ h

/- HOL4: (∀v w. C v w ⇒ C' v w) ∧ (∀env env'. E env env' ⇒ E' env env') ⇒
  lift_value_rel C E v w ⇒ lift_value_rel C' E' v w -/
theorem lift_value_rel_mono :
  ∀ (C C' : VR) (E E' : EnvV → EnvV → Prop) (a b : semanticPrimitives.v),
    (∀ x y, C x y → C' x y) ∧ (∀ s t, E s t → E' s t) →
    lift_value_rel C E a b → lift_value_rel C' E' a b := by
  intro C C' E E' a b ⟨hc, he⟩ hab
  intro Q ql qp qc qv qcl qr qe
  exact hab Q ql qp qc qv
    (fun s x e t y d h => qcl s x e t y d (hc _ _ h))
    (fun s fs x t gs y h => qr s fs x t gs y (hc _ _ h))
    (fun s t i h => qe s t i (he _ _ h))

/- HOL4: (∀n p x. MEM x (pat_bindings p) ⇒ bump x 0 ≤ bump_pat n p) ∧
  (∀n ps x. MEM x (pats_bindings ps) ⇒ bump x 0 ≤ bump_pats n ps) -/
theorem bump_pattern_names : (∀ n p x, MEM x (pat_bindings p) → bump x 0 ≤ bump_pat n p) ∧
  (∀ n ps x, MEM x (pats_bindings ps) → bump x 0 ≤ bump_pats n ps) := by
  have both : ∀ k,
      (∀ p, sizeOf p < k → ∀ n x, MEM x (pat_bindings p) → bump x 0 ≤ bump_pat n p) ∧
      (∀ ps, sizeOf ps < k → ∀ n x, MEM x (pats_bindings ps) → bump x 0 ≤ bump_pats n ps) := by
    intro k
    induction k with
    | zero => constructor <;> intros <;> omega
    | succ k ih =>
      constructor
      · intro p hp n x hx
        cases p <;> simp [pat_bindings,bump_pat] at hx hp ⊢
        case Pvar => subst x; exact bump_mono (Nat.zero_le _)
        case Pcon => exact ih.2 _ (by omega) _ _ hx
        case Pref => exact ih.1 _ (by omega) _ _ hx
        case Ptannot => exact ih.1 _ (by omega) _ _ hx
        case Pas =>
          rcases hx with hm|rfl
          · exact ih.1 _ (by omega) _ _ hm
          · exact Nat.le_trans (bump_mono (Nat.zero_le _)) (bump_patterns_le.1 _ _)
      · rintro (_|⟨p,ps⟩) hp n x hx
        · cases hx
        · simp at hp
          rw [pats_bindings] at hx
          rw [bump_pats]
          rcases List.mem_append.mp hx with h|h
          · exact ih.2 ps (by omega) _ _ h
          · exact Nat.le_trans (ih.1 p (by omega) _ _ h) (bump_patterns_le.2 _ _)
  exact ⟨fun n p => (both _).1 p (Nat.lt_succ_self _) n,
    fun n ps => (both _).2 ps (Nat.lt_succ_self _) n⟩

/- HOL4: (no_Open (Raise e) ⇔ no_Open e) ∧
  (no_Open (Handle e pes) ⇔ no_Open e ∧ EVERY (λ(p,e). no_Open e) pes) ∧
  (no_Open (Lit l) ⇔ T) ∧
  (no_Open (Con cn es) ⇔ EVERY no_Open es) ∧
  (no_Open (Var v) ⇔ T) ∧
  (no_Open (Fun x e) ⇔ no_Open e) ∧
  (no_Open (App op es) ⇔ EVERY no_Open es) ∧
  (no_Open (Log lop e1 e2) ⇔ no_Open e1 ∧ no_Open e2) ∧
  (no_Open (If e1 e2 e3) ⇔ no_Open e1 ∧ no_Open e2 ∧ no_Open e3) ∧
  (no_Open (Mat e pes) ⇔ no_Open e ∧ EVERY (λ(p,e). no_Open e) pes) ∧
  (no_Open (Let xo e1 e2) ⇔ no_Open e1 ∧ no_Open e2) ∧
  (no_Open (Letrec funs e) ⇔
     no_Open e ∧ EVERY (λ(f,x,e). no_Open e) funs) ∧
  (no_Open (Tannot e t) ⇔ no_Open e) ∧
  (no_Open (Lannot e a) ⇔ no_Open e) ∧
  (no_Open (Open path e) ⇔ F) ∧
  (no_Open (Assert e sa) ⇔ no_Open e) -/
theorem no_Open_thm :
  (∀ e : exp, source_dce.no_Open (Raise e) ↔ source_dce.no_Open e) ∧
  (∀ (e : exp) (pes : Rows), source_dce.no_Open (Handle e pes) ↔ source_dce.no_Open e ∧ EVERY (fun p => source_dce.no_Open p.2) pes) ∧
  (∀ l : lit, source_dce.no_Open (Lit l) ↔ True) ∧
  (∀ (cn : Option («namespace».id modN conN)) (es : List exp), source_dce.no_Open (Con cn es) ↔ EVERY source_dce.no_Open es) ∧
  (∀ i : «namespace».id modN varN, source_dce.no_Open (Ident i) ↔ True) ∧
  (∀ (x : varN) (e : exp), source_dce.no_Open (Fun x e) ↔ source_dce.no_Open e) ∧
  (∀ (op : ast.op) (es : List exp), source_dce.no_Open (App op es) ↔ EVERY source_dce.no_Open es) ∧
  (∀ (lop : ast.lop) (e1 e2 : exp), source_dce.no_Open (Log lop e1 e2) ↔ source_dce.no_Open e1 ∧ source_dce.no_Open e2) ∧
  (∀ (e1 e2 e3 : exp), source_dce.no_Open (If e1 e2 e3) ↔ source_dce.no_Open e1 ∧ source_dce.no_Open e2 ∧ source_dce.no_Open e3) ∧
  (∀ (e : exp) (pes : Rows), source_dce.no_Open (Mat e pes) ↔ source_dce.no_Open e ∧ EVERY (fun p => source_dce.no_Open p.2) pes) ∧
  (∀ (xo : Option varN) (e1 e2 : exp), source_dce.no_Open (Let xo e1 e2) ↔ source_dce.no_Open e1 ∧ source_dce.no_Open e2) ∧
  (∀ (funs : Funs) (e : exp), source_dce.no_Open (Letrec funs e) ↔ source_dce.no_Open e ∧ EVERY (fun f => source_dce.no_Open f.2.2) funs) ∧
  (∀ (e : exp) (t : ast_t), source_dce.no_Open (Tannot e t) ↔ source_dce.no_Open e) ∧
  (∀ (e : exp) (a : locs), source_dce.no_Open (Lannot e a) ↔ source_dce.no_Open e) ∧
  (∀ (path : List modN) (e : exp), source_dce.no_Open (Open path e) ↔ False) ∧
  (∀ (e : exp) (sa : shape_assert), source_dce.no_Open (Assert e sa) ↔ source_dce.no_Open e) := by
  simp [source_dce.no_Open, every_exp, source_dce.is_Open]

/- HOL4: ∀e t tree limit captures.
    annotate_exp t e = (tree,limit,captures) ⇒
    source_dce$no_Open (tree_exp tree) = source_dce$no_Open e ∧
    exp_names (tree_exp tree) = exp_names e ∧
    ∀constructors.
      check_exp_constructors constructors (tree_exp tree) =
      check_exp_constructors constructors e -/
theorem annotate_exp_tree_properties : ∀ e t tree limit captures,
    annotate_exp t e = (tree,limit,captures) →
    source_dce.no_Open (tree_exp tree) = source_dce.no_Open e ∧
    exp_names (tree_exp tree) = exp_names e ∧
    ∀ constructors,
      check_exp_constructors constructors (tree_exp tree) =
      check_exp_constructors constructors e := by
  intro e
  induction e using (_root_.measure (sizeOf : exp → Nat)).wf.induction with
  | h e ih =>
    intro t tree limit captures ha
    cases e with
    | Tannot e a =>
      rw [annotate_exp] at ha
      have hi := ih e (show sizeOf e < sizeOf (Tannot e a) by simp <;> omega) t tree limit captures ha
      simpa [source_dce.no_Open,every_exp,source_dce.is_Open,exp_names,check_exp_constructors] using hi
    | Lannot e a =>
      rw [annotate_exp] at ha
      have hi := ih e (show sizeOf e < sizeOf (Lannot e a) by simp <;> omega) t tree limit captures ha
      simpa [source_dce.no_Open,every_exp,source_dce.is_Open,exp_names,check_exp_constructors] using hi
    | Ident i =>
      cases i <;> simp only [annotate_exp,Prod.mk.injEq] at ha <;>
        rw [← ha.1] <;> exact ⟨rfl,rfl,fun _ => rfl⟩
    | _ =>
      simp only [annotate_exp,Prod.mk.injEq] at ha
      rw [← ha.1]
      exact ⟨rfl,rfl,fun _ => rfl⟩

/- HOL4: (∀t e tree n fvs x.
    annotate_exp t e = (tree,n,fvs) ∧ source_dce$no_Open e ∧
    x ∈ exp_names e ⇒ bump x 0 ≤ n) ∧
  (∀t es trees n fvs x.
    annotate_exps t es = (trees,n,fvs) ∧ EVERY source_dce$no_Open es ∧
    x ∈ exp_names_exps es ⇒ bump x 0 ≤ n) ∧
  (∀t pes trees n fvs x.
    annotate_pes t pes = (trees,n,fvs) ∧
    EVERY (λ(p,e). source_dce$no_Open e) pes ∧
    x ∈ exp_names_pes pes ⇒ bump x 0 ≤ n) ∧
  (∀t funs trees n fvs x.
    annotate_funs t funs = (trees,n,fvs) ∧
    EVERY (λ(f,x,e). source_dce$no_Open e) funs ∧
    x ∈ exp_names_funs funs ⇒ bump x 0 ≤ n) -/
theorem annotate_all_name_bound : (∀ t e tree n fvs x,
    annotate_exp t e = (tree,n,fvs) ∧ source_dce.no_Open e ∧
    x ∈ exp_names e → bump x 0 ≤ n) ∧
  (∀ t es trees n fvs x,
    annotate_exps t es = (trees,n,fvs) ∧ EVERY source_dce.no_Open es ∧
    x ∈ exp_names_exps es → bump x 0 ≤ n) ∧
  (∀ t pes trees n fvs x,
    annotate_pes t pes = (trees,n,fvs) ∧
    EVERY (fun (p,e) => source_dce.no_Open e) pes ∧
    x ∈ exp_names_pes pes → bump x 0 ≤ n) ∧
  (∀ t funs trees n fvs x,
    annotate_funs t funs = (trees,n,fvs) ∧
    EVERY (fun (f,x,e) => source_dce.no_Open e) funs ∧
    x ∈ exp_names_funs funs → bump x 0 ≤ n) := by
  suffices h : ∀ t, (∀ e tree n fvs x,
      annotate_exp t e = (tree,n,fvs) ∧ source_dce.no_Open e ∧
      x ∈ exp_names e → bump x 0 ≤ n) ∧
      (∀ pes trees n fvs x,
      annotate_pes t pes = (trees,n,fvs) ∧
      EVERY (fun (p,e) => source_dce.no_Open e) pes ∧
      x ∈ exp_names_pes pes → bump x 0 ≤ n) ∧
      (∀ funs trees n fvs x,
      annotate_funs t funs = (trees,n,fvs) ∧
      EVERY (fun (f,x,e) => source_dce.no_Open e) funs ∧
      x ∈ exp_names_funs funs → bump x 0 ≤ n) ∧
      (∀ es trees n fvs x,
      annotate_exps t es = (trees,n,fvs) ∧ EVERY source_dce.no_Open es ∧
      x ∈ exp_names_exps es → bump x 0 ≤ n) by
    exact ⟨fun t => (h t).1,fun t => (h t).2.2.2,fun t => (h t).2.1,fun t => (h t).2.2.1⟩
  intro t
  apply annotate_exp.mutual_induct t
  · rintro l _ _ _ x ⟨he,ho,hx⟩
    rw [annotate_exp] at he
    cases he
    change exp_names _ _ at hx
    rw [exp_names] at hx
    cases hx
  · rintro c es a n u ha i _ _ _ x ⟨he,ho,hx⟩
    rw [annotate_exp, ha] at he
    cases he
    change exp_names _ _ at hx
    rw [exp_names] at hx
    simp only [source_dce.no_Open,every_exp,source_dce.is_Open,not_false_eq_true,true_and] at ho
    exact i _ _ _ _ ⟨ha,ho,hx⟩
  · rintro f e a n u ha i _ _ _ x ⟨he,ho,hx⟩
    rw [annotate_exp, ha] at he
    cases he
    change exp_names _ _ at hx
    rw [exp_names] at hx
    simp only [source_dce.no_Open,every_exp,source_dce.is_Open,not_false_eq_true,true_and] at ho
    rcases hx with rfl|hx
    · exact bump_mono (Nat.zero_le _)
    · exact Nat.le_trans (i _ _ _ _ ⟨ha,ho,hx⟩) bump_le
  · rintro fs e a n u ha b m v hb i j _ _ _ x ⟨he,ho,hx⟩
    rw [annotate_exp, ha, hb] at he
    cases he
    change exp_names _ _ at hx
    rw [exp_names] at hx
    simp only [source_dce.no_Open,every_exp,source_dce.is_Open,not_false_eq_true,true_and] at ho
    apply Nat.le_trans _ bump_all_le
    rcases hx with hx|hx
    · exact Nat.le_trans (i _ _ _ _ ⟨ha,ho.2,hx⟩) (Nat.le_max_left _ _)
    · exact Nat.le_trans (j _ _ _ _ ⟨hb,ho.1,hx⟩) (Nat.le_max_right _ _)
  · rintro id s n h _ _ _ x ⟨he,ho,hx⟩
    change exp_names _ _ at hx
    cases id <;> simp only [annotate_exp,Prod.mk.injEq] at he <;>
      simp [exp_names,INSERT,EMPTY] at hx
    rw [← he.2.1,hx]
    exact Nat.le_refl _
  · rintro o es a n u ha i _ _ _ x ⟨he,ho,hx⟩
    rw [annotate_exp, ha] at he
    cases he
    change exp_names _ _ at hx
    rw [exp_names] at hx
    simp only [source_dce.no_Open,every_exp,source_dce.is_Open,not_false_eq_true,true_and] at ho
    exact i _ _ _ _ ⟨ha,ho,hx⟩
  · rintro l e d a n u ha b m v hb i j _ _ _ x ⟨he,ho,hx⟩
    rw [annotate_exp, ha, hb] at he
    cases he
    change exp_names _ _ at hx
    rw [exp_names] at hx
    simp only [source_dce.no_Open,every_exp,source_dce.is_Open,not_false_eq_true,true_and] at ho
    rcases hx with hx|hx
    · exact Nat.le_trans (i _ _ _ _ ⟨ha,ho.1,hx⟩) (Nat.le_max_left _ _)
    · exact Nat.le_trans (j _ _ _ _ ⟨hb,ho.2,hx⟩) (Nat.le_max_right _ _)
  · rintro e d g a n u ha b m v hb c k w hc i j r _ _ _ x ⟨he,ho,hx⟩
    rw [annotate_exp, ha, hb, hc] at he
    cases he
    change exp_names _ _ at hx
    rw [exp_names] at hx
    simp only [source_dce.no_Open,every_exp,source_dce.is_Open,not_false_eq_true,true_and] at ho
    rcases hx with (hx|hx)|hx
    · exact Nat.le_trans (i _ _ _ _ ⟨ha,ho.1,hx⟩) (Nat.le_max_left _ _)
    · have := j _ _ _ _ ⟨hb,ho.2.1,hx⟩; omega
    · have := r _ _ _ _ ⟨hc,ho.2.2,hx⟩; omega
  · rintro o e d a n u ha b m v hb i j _ _ _ x ⟨he,ho,hx⟩
    rw [annotate_exp, ha, hb] at he
    cases he
    change exp_names _ _ at hx
    cases o <;> rw [exp_names] at hx
    all_goals simp only [source_dce.no_Open,every_exp,source_dce.is_Open,not_false_eq_true,true_and] at ho
    · rcases hx with hx|hx
      · exact Nat.le_trans (i _ _ _ _ ⟨ha,ho.1,hx⟩) (Nat.le_max_left _ _)
      · exact Nat.le_trans (j _ _ _ _ ⟨hb,ho.2,hx⟩) (Nat.le_max_right _ _)
    · rcases hx with rfl|hx
      · exact bump_mono (Nat.zero_le _)
      apply Nat.le_trans _ bump_le
      rcases hx with hx|hx
      · exact Nat.le_trans (i _ _ _ _ ⟨ha,ho.1,hx⟩) (Nat.le_max_left _ _)
      · exact Nat.le_trans (j _ _ _ _ ⟨hb,ho.2,hx⟩) (Nat.le_max_right _ _)
  · rintro e a n u ha i _ _ _ x ⟨he,ho,hx⟩
    rw [annotate_exp, ha] at he
    cases he
    change exp_names _ _ at hx
    rw [exp_names] at hx
    simp only [source_dce.no_Open,every_exp,source_dce.is_Open,not_false_eq_true,true_and] at ho
    exact i _ _ _ _ ⟨ha,ho,hx⟩
  · rintro e ps a n u ha b m v hb i j _ _ _ x ⟨he,ho,hx⟩
    rw [annotate_exp, ha, hb] at he
    cases he
    change exp_names _ _ at hx
    rw [exp_names] at hx
    simp only [source_dce.no_Open,every_exp,source_dce.is_Open,not_false_eq_true,true_and] at ho
    rcases hx with hx|hx
    · exact Nat.le_trans (i _ _ _ _ ⟨ha,ho.1,hx⟩) (Nat.le_max_left _ _)
    · exact Nat.le_trans (j _ _ _ _ ⟨hb,ho.2,hx⟩) (Nat.le_max_right _ _)
  · rintro e ps a n u ha b m v hb i j _ _ _ x ⟨he,ho,hx⟩
    rw [annotate_exp, ha, hb] at he
    cases he
    change exp_names _ _ at hx
    rw [exp_names] at hx
    simp only [source_dce.no_Open,every_exp,source_dce.is_Open,not_false_eq_true,true_and] at ho
    rcases hx with hx|hx
    · exact Nat.le_trans (i _ _ _ _ ⟨ha,ho.1,hx⟩) (Nat.le_max_left _ _)
    · exact Nat.le_trans (j _ _ _ _ ⟨hb,ho.2,hx⟩) (Nat.le_max_right _ _)
  · rintro e d i _ _ _ x ⟨he,ho,hx⟩
    change exp_names _ _ at hx
    rw [exp_names] at hx
    rw [annotate_exp] at he
    exact i _ _ _ _ ⟨he,by simpa [source_dce.no_Open,every_exp,source_dce.is_Open] using ho,hx⟩
  · rintro e d i _ _ _ x ⟨he,ho,hx⟩
    change exp_names _ _ at hx
    rw [exp_names] at hx
    rw [annotate_exp] at he
    exact i _ _ _ _ ⟨he,by simpa [source_dce.no_Open,every_exp,source_dce.is_Open] using ho,hx⟩
  · rintro e sa a n u ha i _ _ _ x ⟨he,ho,hx⟩
    rw [annotate_exp, ha] at he
    cases he
    change exp_names _ _ at hx
    rw [exp_names] at hx
    simp only [source_dce.no_Open,every_exp,source_dce.is_Open,not_false_eq_true,true_and] at ho
    exact i _ _ _ _ ⟨ha,ho,hx⟩
  · rintro p e _ _ _ x ⟨he,ho,hx⟩
    simp [source_dce.no_Open,every_exp,source_dce.is_Open] at ho
  · rintro _ _ _ x ⟨he,ho,hx⟩
    rw [annotate_pes] at he
    cases he
    change exp_names_pes _ _ at hx
    rw [exp_names_pes] at hx
    cases hx
  · rintro p e ps a n u ha b m v hb i j _ _ _ x ⟨he,ho,hx⟩
    rw [annotate_pes, ha, hb] at he
    cases he
    change exp_names_pes _ _ at hx
    rw [exp_names_pes] at hx
    rcases hx with (hx|hx)|hx
    · exact Nat.le_trans (bump_pattern_names.1 _ _ _ hx) (Nat.le_max_left _ _)
    · exact Nat.le_trans (i _ _ _ _ ⟨ha,ho.1,hx⟩)
        (Nat.le_trans (bump_patterns_le.1 _ _) (Nat.le_max_left _ _))
    · exact Nat.le_trans (j _ _ _ _ ⟨hb,ho.2,hx⟩) (Nat.le_max_right _ _)
  · rintro _ _ _ x ⟨he,ho,hx⟩
    rw [annotate_exps] at he
    cases he
    change exp_names_exps _ _ at hx
    rw [exp_names_exps] at hx
    cases hx
  · rintro e a n u ha i _ _ _ x ⟨he,ho,hx⟩
    rw [annotate_exps, ha] at he
    simp only [if_true] at he
    cases he
    change exp_names_exps _ _ at hx
    rw [exp_names_exps] at hx
    rcases hx with hx|hx
    · exact i _ _ _ _ ⟨ha,ho.1,hx⟩
    · rw [exp_names_exps] at hx
      cases hx
  · rintro e es a n u ha hn b m v hb i j _ _ _ x ⟨he,ho,hx⟩
    simp only [annotate_exps, ha, if_neg hn, hb] at he
    cases he
    change exp_names_exps _ _ at hx
    rw [exp_names_exps] at hx
    rcases hx with hx|hx
    · exact Nat.le_trans (i _ _ _ _ ⟨ha,ho.1,hx⟩) (Nat.le_max_left _ _)
    · exact Nat.le_trans (j _ _ _ _ ⟨hb,ho.2,hx⟩) (Nat.le_max_right _ _)
  · rintro _ _ _ x ⟨he,ho,hx⟩
    rw [annotate_funs] at he
    cases he
    change exp_names_funs _ _ at hx
    rw [exp_names_funs] at hx
    cases hx
  · rintro f y e fs a n u ha b m v hb i j _ _ _ x ⟨he,ho,hx⟩
    rw [annotate_funs, ha, hb] at he
    cases he
    change exp_names_funs _ _ at hx
    rw [exp_names_funs] at hx
    rcases hx with rfl|rfl|hx|hx
    · exact Nat.le_trans (bump_mono (Nat.zero_le _)) (Nat.le_max_left _ _)
    · exact Nat.le_trans (bump_mono (Nat.zero_le _)) (Nat.le_trans bump_le (Nat.le_max_left _ _))
    · exact Nat.le_trans (i _ _ _ _ ⟨ha,ho.1,hx⟩)
        (Nat.le_trans bump_le (Nat.le_trans bump_le (Nat.le_max_left _ _)))
    · exact Nat.le_trans (j _ _ _ _ ⟨hb,ho.2,hx⟩) (Nat.le_max_right _ _)

/- HOL4: x ≠ z ⇒ rename_var (ren |+ (x,y)) (Short z) = rename_var ren (Short z) -/
theorem rename_var_bind_other : x ≠ z → rename_var (FUPDATE ren (x,y)) (Short z) = rename_var ren (Short z) := by
  intro h
  simp [rename_var, FUPDATE, FLOOKUP, Ne.symm h]

/- HOL4: lift_env_rel R (fdomsub fvs x) ren env env' ∧ R v v' ∧
  (∀z. z ∈ FDOM fvs ∧ z ≠ x ⇒
    rename_var ren (Short z) ≠ (Short y:(mlstring,mlstring) id)) ⇒
  lift_env_rel R fvs (ren |+ (x,y))
    (env with v := nsBind x v env.v)
    (env' with v := nsBind y v' env'.v) -/
theorem lift_env_rel_rename_bind {α : Type} (R : v → α → Prop) (fvs : Names) (ren : Ren)
    (env : EnvV) (env' : sem_env α) (x y : varN) (value : v) (value' : α) :
  lift_env_rel R (fdomsub fvs x) ren env env' ∧ R value value' ∧
  (∀ z, FDOM fvs z ∧ z ≠ x →
    rename_var ren (Short z) ≠ Short y) →
  lift_env_rel R fvs (FUPDATE ren (x,y))
    {env with v := nsBind x value env.v}
    {env' with v := nsBind y value' env'.v} := by
  rcases env with ⟨⟨xs,ms⟩,c⟩
  rcases env' with ⟨⟨ys,ns⟩,d⟩
  rintro ⟨⟨hc,hl,hs⟩,hv,hn⟩
  refine ⟨hc,fun m i => hl m i,?_⟩
  intro z hz
  by_cases he : x = z
  · subst z
    rw [rename_var_bind]
    simp [nsLookup,nsBind,ALOOKUP,OPTREL,hv]
  rw [rename_var_bind_other he]
  have ha := hn z ⟨hz,Ne.symm he⟩
  have hb : FDOM (fdomsub fvs x) z := by
    simpa [FDOM,fdomsub,DRESTRICT,COMPL,INSERT,EMPTY,Ne.symm he] using hz
  specialize hs z hb
  unfold rename_var at ha hs ⊢
  simp only [ne_eq,«namespace».id.Short.injEq] at ha
  simpa [nsLookup,nsBind,ALOOKUP,he,Ne.symm ha] using hs

/- HOL4: lift_match_rel R r r' ⇔
    r = No_match ∧ r' = No_match ∨
    r = Match_type_error ∧ r' = Match_type_error ∨
    ∃bs bs'. r = Match bs ∧ r' = Match bs' ∧
      LIST_REL (λa b. FST a = FST b ∧ R (SND a) (SND b)) bs bs' -/
theorem lift_match_rel_cases : ∀ (R : α → β → Prop) (r : match_result (List (γ × α)))
    (r' : match_result (List (γ × β))),
  lift_match_rel R r r' ↔
    (r = No_match ∧ r' = No_match) ∨
    (r = Match_type_error ∧ r' = Match_type_error) ∨
    (∃ bs bs', r = Match bs ∧ r' = Match bs' ∧
      LIST_REL (fun a b => a.1 = b.1 ∧ R a.2 b.2) bs bs') := by
  intro R r r'
  cases r <;> cases r' <;> simp [lift_match_rel]

/- HOL4: (∀envC refs p v bs refs' v' bs' C E.
    lift_value_rel C E v v' ∧
    LIST_REL (λa b. a.1 = b.1 ∧ lift_value_rel C E a.2 b.2) bs bs' ∧
    (∀loc. OPTREL (sv_rel (lift_value_rel C E))
      (store_lookup loc refs) (store_lookup loc refs')) ⇒
    lift_match_rel (lift_value_rel C E)
      (pmatch envC refs p v bs) (pmatch envC refs' p v' bs')) ∧
  (∀envC refs ps vs bs refs' vs' bs' C E.
    LIST_REL (lift_value_rel C E) vs vs' ∧
    LIST_REL (λa b. a.1 = b.1 ∧ lift_value_rel C E a.2 b.2) bs bs' ∧
    (∀loc. OPTREL (sv_rel (lift_value_rel C E))
      (store_lookup loc refs) (store_lookup loc refs')) ⇒
    lift_match_rel (lift_value_rel C E)
      (pmatch_list envC refs ps vs bs) (pmatch_list envC refs' ps vs' bs')) -/
theorem lift_value_rel_pmatch :
  (∀ (envC : CEnv) (refs refs' : List (store_v v)) (p : pat) (a a' : v)
      (bs bs' : List (varN × v)) (C : VR) (E : EnvV → EnvV → Prop),
    lift_value_rel C E a a' ∧
    LIST_REL (fun x y => x.1 = y.1 ∧ lift_value_rel C E x.2 y.2) bs bs' ∧
    (∀ loc, OPTREL (sv_rel (lift_value_rel C E))
      (store_lookup loc refs) (store_lookup loc refs')) →
    lift_match_rel (lift_value_rel C E)
      (pmatch envC refs p a bs) (pmatch envC refs' p a' bs')) ∧
  (∀ (envC : CEnv) (refs refs' : List (store_v v)) (ps : List pat) (vs vs' : List v)
      (bs bs' : List (varN × v)) (C : VR) (E : EnvV → EnvV → Prop),
    LIST_REL (lift_value_rel C E) vs vs' ∧
    LIST_REL (fun x y => x.1 = y.1 ∧ lift_value_rel C E x.2 y.2) bs bs' ∧
    (∀ loc, OPTREL (sv_rel (lift_value_rel C E))
      (store_lookup loc refs) (store_lookup loc refs')) →
    lift_match_rel (lift_value_rel C E)
      (pmatch_list envC refs ps vs bs) (pmatch_list envC refs' ps vs' bs')) := by
  let P := fun p => ∀ (c : CEnv) s t x y bs ds (C : VR) (E : EnvV → EnvV → Prop),
    lift_value_rel C E x y ∧
    LIST_REL (fun (a b : varN × v) => a.1 = b.1 ∧ lift_value_rel C E a.2 b.2) bs ds ∧
    (∀ loc, OPTREL (sv_rel (lift_value_rel C E)) (store_lookup loc s) (store_lookup loc t)) →
    lift_match_rel (lift_value_rel C E) (pmatch c s p x bs) (pmatch c t p y ds)
  let Q := fun ps => ∀ (c : CEnv) s t xs ys bs ds (C : VR) (E : EnvV → EnvV → Prop),
    LIST_REL (lift_value_rel C E) xs ys ∧
    LIST_REL (fun (a b : varN × v) => a.1 = b.1 ∧ lift_value_rel C E a.2 b.2) bs ds ∧
    (∀ loc, OPTREL (sv_rel (lift_value_rel C E)) (store_lookup loc s) (store_lookup loc t)) →
    lift_match_rel (lift_value_rel C E) (pmatch_list c s ps xs bs) (pmatch_list c t ps ys ds)
  have hn : Q [] := by
    rintro c s t xs ys bs ds C E ⟨h,hb,_⟩
    cases xs <;> cases ys <;> simp_all only [LIST_REL,pmatch_list,lift_match_rel]
  have hc : ∀ p ps, P p → Q ps → Q (p::ps) := by
    rintro p ps hp ih c s t xs ys bs ds C E ⟨h,hb,hs⟩
    rcases xs with _|⟨x,xs⟩ <;> rcases ys with _|⟨y,ys⟩
    · simp [pmatch_list,lift_match_rel]
    · cases h
    · cases h
    have hh := hp c s t x y bs ds C E ⟨h.1,hb,hs⟩
    rw [pmatch_list,pmatch_list]
    generalize pmatch c s p x bs = a at *
    generalize pmatch c t p y ds = b at *
    cases a <;> cases b <;> simp only [lift_match_rel] at hh <;> try contradiction
    all_goals try solve | exact ih c s t xs ys _ _ C E ⟨h.2,hh,hs⟩
    all_goals try solve | trivial
    have ht := ih c s t xs ys bs ds C E ⟨h.2,hb,hs⟩
    generalize pmatch_list c s ps xs bs = a at *
    generalize pmatch_list c t ps ys ds = b at *
    cases a <;> cases b <;> simp_all only [lift_match_rel]
  obtain ⟨hl,hp,hv,hw,hf,hr,he⟩ := lift_value_rel_cases_l
  have one : ∀ p, P p := by
    apply pat.rec (motive_1 := P) (motive_2 := Q)
    · rintro c s t x y bs ds C E ⟨_,hb,_⟩
      rw [pmatch,pmatch]; exact hb
    · rintro n c s t x y bs ds C E ⟨h,hb,_⟩
      rw [pmatch,pmatch]; exact ⟨⟨rfl,h⟩,hb⟩
    · rintro l c s t x y bs ds C E ⟨h,hb,hs⟩
      cases x <;> simp only [hl,hp,hv,hw,hf,hr,he] at h
      · subst y
        rw [pmatch,pmatch]
        split
        · exact hb
        · split <;> trivial
      · obtain ⟨ys,rfl,hys⟩ := h; simp [pmatch,lift_match_rel]
      · obtain ⟨_,_,_,rfl,_⟩ := h; simp [pmatch,lift_match_rel]
      · obtain ⟨_,_,_,rfl,_⟩ := h; simp [pmatch,lift_match_rel]
      · subst y; simp [pmatch,lift_match_rel]
      · obtain ⟨_,rfl,_⟩ := h; simp [pmatch,lift_match_rel]
      · obtain ⟨_,rfl,_⟩ := h; simp [pmatch,lift_match_rel]
    · rintro cn ps ih c s t x y bs ds C E ⟨h,hb,hs⟩
      cases x <;> simp only [hl,hp,hv,hw,hf,hr,he] at h
      · subst y; cases cn <;> simp [pmatch,lift_match_rel]
      · obtain ⟨ys,rfl,hys⟩ := h
        rename_i st xs
        have len : LENGTH xs = LENGTH ys := Aux.PartB_LIST_REL_length _ _ _ hys
        have hm := ih c s t xs ys bs ds C E ⟨hys,hb,hs⟩
        cases cn <;> cases st <;> simp only [pmatch,len]
        all_goals repeat' first | exact hm | trivial | split
      · obtain ⟨_,_,_,rfl,_⟩ := h; cases cn <;> simp [pmatch,lift_match_rel]
      · obtain ⟨_,_,_,rfl,_⟩ := h; cases cn <;> simp [pmatch,lift_match_rel]
      · subst y; cases cn <;> simp [pmatch,lift_match_rel]
      · obtain ⟨_,rfl,_⟩ := h; cases cn <;> simp [pmatch,lift_match_rel]
      · obtain ⟨_,rfl,_⟩ := h; cases cn <;> simp [pmatch,lift_match_rel]
    · rintro p ih c s t x y bs ds C E ⟨h,hb,hs⟩
      cases x <;> simp only [hl,hp,hv,hw,hf,hr,he] at h
      · subst y; simp [pmatch,lift_match_rel]
      · obtain ⟨ys,rfl,hys⟩ := h; simp [pmatch,lift_match_rel]
      · obtain ⟨_,_,_,rfl,_⟩ := h; simp [pmatch,lift_match_rel]
      · obtain ⟨_,_,_,rfl,_⟩ := h; simp [pmatch,lift_match_rel]
      · subst y
        rename_i b n
        have hh := hs n
        rw [pmatch,pmatch]
        generalize store_lookup n s = a at *
        generalize store_lookup n t = d at *
        rcases a with _|⟨_|_|_|_⟩ <;> rcases d with _|⟨_|_|_|_⟩ <;>
          simp only [OPTREL,sv_rel] at hh <;> try contradiction
        all_goals try solve | trivial
        exact ih c s t _ _ bs ds C E ⟨hh,hb,hs⟩
      · obtain ⟨_,rfl,_⟩ := h; simp [pmatch,lift_match_rel]
      · obtain ⟨_,rfl,_⟩ := h; simp [pmatch,lift_match_rel]
    · rintro p n ih c s t x y bs ds C E ⟨h,hb,hs⟩
      rw [pmatch,pmatch]
      exact ih c s t x y _ _ C E ⟨h,⟨⟨rfl,h⟩,hb⟩,hs⟩
    · rintro p ty ih c s t x y bs ds C E h
      rw [pmatch,pmatch]
      exact ih c s t x y bs ds C E h
    · exact hn
    · exact hc
  have many : ∀ ps, Q ps := by
    intro ps
    induction ps with
    | nil => exact hn
    | cons p ps ih => exact hc _ _ (one p) ih
  exact ⟨fun c s t p => one p c s t,fun c s t ps => many ps c s t⟩

/- HOL4: ∀ps envC refs refs' v v' C E.
    lift_value_rel C E v v' ∧
    LIST_REL (sv_rel (lift_value_rel C E)) refs refs' ⇒
    can_pmatch_all envC refs ps v = can_pmatch_all envC refs' ps v' -/
theorem lift_can_pmatch_all : ∀ ps envC refs refs' v v' C E,
    lift_value_rel C E v v' ∧
    LIST_REL (sv_rel (lift_value_rel C E)) refs refs' →
    can_pmatch_all envC refs ps v = can_pmatch_all envC refs' ps v' := by
  intro ps c s t x y C E h
  induction ps with
  | nil => simp [can_pmatch_all]
  | cons p ps ih =>
    have hm := lift_value_rel_pmatch.1 c s t p x y [] [] C E
      ⟨h.1,True.intro,fun n => LIST_REL_OPTREL_store_lookup _ _ _ n h.2⟩
    rw [can_pmatch_all,can_pmatch_all,ih]
    generalize pmatch c s p x [] = a at *
    generalize pmatch c t p y [] = b at *
    cases a <;> cases b <;> simp_all [lift_match_rel]

/- HOL4: lift_env_rel R (delete_all (MAP FST funs) fvs) ren env env' ∧
  (∀x y. x ∈ FDOM fvs ∧
    rename_var ren (Short x) = (Short y:(mlstring,mlstring) id) ⇒
    (MEM x (MAP FST funs) ⇔ MEM y (MAP FST funs')) ∧
    (MEM x (MAP FST funs) ⇒
      R (Recclosure env funs x) (Recclosure capture_env funs' y))) ⇒
  lift_env_rel R fvs ren
    (env with v := build_rec_env funs env env.v)
    (env' with v := build_rec_env funs' capture_env env'.v) -/
theorem lift_env_rel_build_rec_env (R : VR) (fvs : Names) (ren : Ren)
    (env env' capture_env : EnvV) (funs funs' : Funs) (y : varN) :
  lift_env_rel R (delete_all (funs.map Prod.fst) fvs) ren env env' ∧
  (∀ x y, FDOM fvs x ∧ rename_var ren (Short x) = Short y →
    (MEM x (funs.map Prod.fst) ↔ MEM y (funs'.map Prod.fst)) ∧
    (MEM x (funs.map Prod.fst) →
      R (Recclosure env funs x) (Recclosure capture_env funs' y))) →
  lift_env_rel R fvs ren
    {env with v := build_rec_env funs env env.v}
    {env' with v := build_rec_env funs' capture_env env'.v} := by
  rintro ⟨⟨hc,hl,hs⟩,hm⟩
  refine ⟨hc,?_,?_⟩
  · intro m i
    simpa only [nsLookup_build_rec_env] using hl m i
  · intro x hx
    obtain ⟨z,hz⟩ : ∃ z, rename_var ren (Short x) = Short z := by
      exact ⟨(FLOOKUP ren x).getD x,rfl⟩
    obtain ⟨he,hr⟩ := hm _ _ ⟨hx,hz⟩
    simp only [hz,nsLookup_build_rec_env]
    by_cases h : MEM x (funs.map Prod.fst)
    · rw [if_pos h,if_pos (he.mp h)]
      exact hr h
    · rw [if_neg h,if_neg (mt he.mpr h),← hz]
      apply hs
      change (FLOOKUP (delete_all _ _) x).isSome
      rw [delete_all_lookup,if_neg h]
      exact hx

/- HOL4: (∀t e tree n fvs.
    annotate_exp t e = (tree,n,fvs) ∧ source_dce$no_Open e ⇒
    FDOM fvs = exp_free_names e) ∧
  (∀t es trees n fvs.
    annotate_exps t es = (trees,n,fvs) ∧ EVERY source_dce$no_Open es ⇒
    FDOM fvs = exp_free_names_exps es) ∧
  (∀t pes trees n fvs.
    annotate_pes t pes = (trees,n,fvs) ∧
    EVERY (λ(p,e). source_dce$no_Open e) pes ⇒
    FDOM fvs = exp_free_names_pes pes) ∧
  (∀t funs trees n fvs.
    annotate_funs t funs = (trees,n,fvs) ∧
    EVERY (λ(f,x,e). source_dce$no_Open e) funs ⇒
    FDOM fvs = exp_free_names_funs funs) -/
theorem annotate_free_names : (∀ t e tree n fvs,
    annotate_exp t e = (tree,n,fvs) ∧ source_dce.no_Open e →
    FDOM fvs = exp_free_names e) ∧
  (∀ t es trees n fvs,
    annotate_exps t es = (trees,n,fvs) ∧ EVERY source_dce.no_Open es →
    FDOM fvs = exp_free_names_exps es) ∧
  (∀ t pes trees n fvs,
    annotate_pes t pes = (trees,n,fvs) ∧
    EVERY (fun (p,e) => source_dce.no_Open e) pes →
    FDOM fvs = exp_free_names_pes pes) ∧
  (∀ t funs trees n fvs,
    annotate_funs t funs = (trees,n,fvs) ∧
    EVERY (fun (f,x,e) => source_dce.no_Open e) funs →
    FDOM fvs = exp_free_names_funs funs) := by
  have un : ∀ u v : Names, FDOM (FUNION u v) = UNION (FDOM u) (FDOM v) := by
    intro u v
    funext x
    cases h : u.look x <;> simp [FDOM,FUNION,UNION,h]
  have sub : ∀ (u : Names) x, FDOM (fdomsub u x) = DELETE (FDOM u) x := by
    intro u x
    funext z
    by_cases h : z = x <;> simp [FDOM,fdomsub,DRESTRICT,COMPL,INSERT,DELETE,EMPTY,h]
  suffices h : ∀ t, (∀ e tree n fvs,
      annotate_exp t e = (tree,n,fvs) ∧ source_dce.no_Open e →
      FDOM fvs = exp_free_names e) ∧
      (∀ pes trees n fvs,
      annotate_pes t pes = (trees,n,fvs) ∧
      EVERY (fun (p,e) => source_dce.no_Open e) pes →
      FDOM fvs = exp_free_names_pes pes) ∧
      (∀ funs trees n fvs,
      annotate_funs t funs = (trees,n,fvs) ∧
      EVERY (fun (f,x,e) => source_dce.no_Open e) funs →
      FDOM fvs = exp_free_names_funs funs) ∧
      (∀ es trees n fvs,
      annotate_exps t es = (trees,n,fvs) ∧ EVERY source_dce.no_Open es →
      FDOM fvs = exp_free_names_exps es) by
    exact ⟨fun t => (h t).1,fun t => (h t).2.2.2,fun t => (h t).2.1,fun t => (h t).2.2.1⟩
  intro t
  apply annotate_exp.mutual_induct t
  · rintro l _ _ _ ⟨he,h⟩
    rw [annotate_exp] at he
    cases he
    funext z
    simp [FDOM,str_empty,FEMPTY,exp_free_names,EMPTY]
  · rintro c es a n u ha i _ _ _ ⟨he,h⟩
    rw [annotate_exp, ha] at he
    cases he
    simp only [source_dce.no_Open,every_exp,source_dce.is_Open,not_false_eq_true,true_and] at h
    rw [exp_free_names,i _ _ _ ⟨ha,h⟩]
  · rintro f e a n u ha i _ _ _ ⟨he,h⟩
    rw [annotate_exp, ha] at he
    cases he
    simp only [source_dce.no_Open,every_exp,source_dce.is_Open,not_false_eq_true,true_and] at h
    rw [exp_free_names,sub,i _ _ _ ⟨ha,h⟩]
  · rintro fs e a n u ha b m v hb i j _ _ _ ⟨he,h⟩
    rw [annotate_exp, ha, hb] at he
    cases he
    simp only [source_dce.no_Open,every_exp,source_dce.is_Open,not_false_eq_true,true_and] at h
    rw [exp_free_names,delete_all_domain,un,i _ _ _ ⟨ha,h.2⟩,j _ _ _ ⟨hb,h.1⟩]
    funext z
    simp [DIFF,UNION,or_comm]
  · rintro id s n h _ _ _ ⟨he,h⟩
    cases id <;> simp only [annotate_exp,Prod.mk.injEq] at he <;>
      rw [← he.2.2,exp_free_names] <;> funext z
    · rename_i x _
      by_cases heq : z = x <;> simp [FUPDATE,str_empty,FEMPTY,FDOM,INSERT,EMPTY,heq]
    · simp [FEMPTY,FDOM,str_empty,EMPTY]
  · rintro o es a n u ha i _ _ _ ⟨he,h⟩
    rw [annotate_exp, ha] at he
    cases he
    simp only [source_dce.no_Open,every_exp,source_dce.is_Open,not_false_eq_true,true_and] at h
    rw [exp_free_names,i _ _ _ ⟨ha,h⟩]
  · rintro l e d a n u ha b m v hb i j _ _ _ ⟨he,h⟩
    rw [annotate_exp, ha, hb] at he
    cases he
    simp only [source_dce.no_Open,every_exp,source_dce.is_Open,not_false_eq_true,true_and] at h
    rw [exp_free_names,un,i _ _ _ ⟨ha,h.1⟩,j _ _ _ ⟨hb,h.2⟩]
  · rintro e d g a n u ha b m v hb c k w hc i j r _ _ _ ⟨he,h⟩
    rw [annotate_exp, ha, hb, hc] at he
    cases he
    simp only [source_dce.no_Open,every_exp,source_dce.is_Open,not_false_eq_true,true_and] at h
    rw [exp_free_names,un,un,i _ _ _ ⟨ha,h.1⟩,j _ _ _ ⟨hb,h.2.1⟩,r _ _ _ ⟨hc,h.2.2⟩]
    funext z
    simp [UNION,or_assoc]
  · rintro o e d a n u ha b m v hb i j _ _ _ ⟨he,h⟩
    rw [annotate_exp, ha, hb] at he
    cases he
    simp only [source_dce.no_Open,every_exp,source_dce.is_Open,not_false_eq_true,true_and] at h
    cases o <;> simp [exp_free_names,un,sub,i _ _ _ ⟨ha,h.1⟩,j _ _ _ ⟨hb,h.2⟩]
  · rintro e a n u ha i _ _ _ ⟨he,h⟩
    rw [annotate_exp, ha] at he
    cases he
    simp only [source_dce.no_Open,every_exp,source_dce.is_Open,not_false_eq_true,true_and] at h
    rw [exp_free_names,i _ _ _ ⟨ha,h⟩]
  · rintro e ps a n u ha b m v hb i j _ _ _ ⟨he,h⟩
    rw [annotate_exp, ha, hb] at he
    cases he
    simp only [source_dce.no_Open,every_exp,source_dce.is_Open,not_false_eq_true,true_and] at h
    rw [exp_free_names,un,i _ _ _ ⟨ha,h.1⟩,j _ _ _ ⟨hb,h.2⟩]
  · rintro e ps a n u ha b m v hb i j _ _ _ ⟨he,h⟩
    rw [annotate_exp, ha, hb] at he
    cases he
    simp only [source_dce.no_Open,every_exp,source_dce.is_Open,not_false_eq_true,true_and] at h
    rw [exp_free_names,un,i _ _ _ ⟨ha,h.1⟩,j _ _ _ ⟨hb,h.2⟩]
  · rintro e d i _ _ _ ⟨he,h⟩
    rw [annotate_exp] at he
    rw [exp_free_names]
    exact i _ _ _ ⟨he,by simpa [source_dce.no_Open,every_exp,source_dce.is_Open] using h⟩
  · rintro e d i _ _ _ ⟨he,h⟩
    rw [annotate_exp] at he
    rw [exp_free_names]
    exact i _ _ _ ⟨he,by simpa [source_dce.no_Open,every_exp,source_dce.is_Open] using h⟩
  · rintro e sa a n u ha i _ _ _ ⟨he,h⟩
    rw [annotate_exp, ha] at he
    cases he
    simp only [source_dce.no_Open,every_exp,source_dce.is_Open,not_false_eq_true,true_and] at h
    rw [exp_free_names,i _ _ _ ⟨ha,h⟩]
  · rintro p e _ _ _ ⟨he,h⟩
    simp [source_dce.no_Open,every_exp,source_dce.is_Open] at h
  · rintro _ _ _ ⟨he,h⟩
    rw [annotate_pes] at he
    cases he
    funext z
    simp [FDOM,str_empty,FEMPTY,exp_free_names_pes,EMPTY]
  · rintro p e ps a n u ha b m v hb i j _ _ _ ⟨he,h⟩
    rw [annotate_pes, ha, hb] at he
    cases he
    rw [exp_free_names_pes,un,delete_all_domain,i _ _ _ ⟨ha,h.1⟩,j _ _ _ ⟨hb,h.2⟩]
  · rintro _ _ _ ⟨he,h⟩
    rw [annotate_exps] at he
    cases he
    funext z
    simp [FDOM,str_empty,FEMPTY,exp_free_names_exps,EMPTY]
  · rintro e a n u ha i _ _ _ ⟨he,h⟩
    rw [annotate_exps, ha] at he
    simp only [if_true] at he
    cases he
    rw [exp_free_names_exps,i _ _ _ ⟨ha,h.1⟩]
    funext z
    simp [exp_free_names_exps,UNION,EMPTY]
  · rintro e es a n u ha hn b m v hb i j _ _ _ ⟨he,h⟩
    simp only [annotate_exps, ha, if_neg hn, hb] at he
    cases he
    rw [exp_free_names_exps,un,i _ _ _ ⟨ha,h.1⟩,j _ _ _ ⟨hb,h.2⟩]
  · rintro _ _ _ ⟨he,h⟩
    rw [annotate_funs] at he
    cases he
    funext z
    simp [FDOM,str_empty,FEMPTY,exp_free_names_funs,EMPTY]
  · rintro f y e fs a n u ha b m v hb i j _ _ _ ⟨he,h⟩
    rw [annotate_funs, ha, hb] at he
    cases he
    rw [exp_free_names_funs,un,sub,i _ _ _ ⟨ha,h.1⟩,j _ _ _ ⟨hb,h.2⟩]

/- HOL4: lift_state_fresh (n,ds,used) ∧ name ∈ FDOM used ∧ n ≤ k ⇒ name ≠ make_name k -/
theorem lift_state_fresh_used : lift_state_fresh (n,ds,used) ∧ name ∈ FDOM used ∧ n ≤ k → name ≠ make_name k := by
  rintro ⟨hf, hu, hk⟩ heq
  subst name
  change (FLOOKUP used (make_name k)).isSome at hu
  rw [hf k hk] at hu
  contradiction

/- HOL4: (∀x. x ∈ FDOM used ⇒ bump x 0 ≤ n) ∧
  EVERY (λx. bump x 0 ≤ n) names ⇒
  lift_state_fresh (n,ds,bind_all names used) -/
theorem bind_all_state_fresh : (∀ x, x ∈ FDOM used → bump x 0 ≤ n) ∧
  EVERY (fun x => bump x 0 ≤ n) names →
  lift_state_fresh (n,ds,bind_all names used) := by
  rintro ⟨hu,hs⟩ k hk
  change n ≤ k at hk
  have h : ∀ a, MEM a names → bump a 0 ≤ n := by
    induction names with
    | nil => simp
    | cons b bs ih =>
      simp only [EVERY] at hs
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hs.1
      · exact ih hs.2 a ha
  have hn : ¬MEM (make_name k) names :=
    fun hm => bump_make_name (Nat.le_trans (h _ hm) hk) rfl
  change FLOOKUP (bind_all names used) _ = _
  rw [bind_all_lookup, if_neg hn]
  cases he : FLOOKUP used (make_name k) with
  | none => rfl
  | some v =>
    have hd : make_name k ∈ FDOM used := by
      change (FLOOKUP used _).isSome
      simp [he]
    exact False.elim (bump_make_name (Nat.le_trans (hu _ hd) hk) rfl)

/- HOL4: lift_state_fresh (n,ds,used) ∧ bump x 0 ≤ n ∧
  choose_name bound x (n,ds,used) = (y,st1) ⇒
  lift_state_fresh st1 ∧ FLOOKUP used y = NONE -/
theorem choose_name_state_fresh : lift_state_fresh (n,ds,used) ∧ bump x 0 ≤ n ∧
  choose_name bound x (n,ds,used) = (y,st1) →
  lift_state_fresh st1 ∧ FLOOKUP used y = none := by
  rcases st1 with ⟨m,es,u⟩
  rintro ⟨hs,hx,h⟩
  obtain ⟨_,_,hy,_,hf⟩ := choose_name_fresh ⟨hx,hs,h⟩
  exact ⟨hf,hy⟩

/- HOL4: lift_state_fresh st ⇒ lift_state_fresh (emit_dec d st) -/
theorem emit_dec_state_fresh : lift_state_fresh st → lift_state_fresh (emit_dec d st) := by
  exact fun h => h

/- HOL4: lift_state_fresh st ∧ emit_value e st = (e1,st1) ⇒
  lift_state_fresh st1 -/
theorem emit_value_state_fresh : lift_state_fresh st ∧ emit_value e st = (e1,st1) →
  lift_state_fresh st1 := by
  rcases st with ⟨n,ds,u⟩
  rintro ⟨hs,h⟩
  cases h
  intro k hk
  change n + 1 ≤ k at hk
  have hn : k ≠ n := by omega
  simpa [FUPDATE,FLOOKUP,make_name_injective,hn] using hs k (show n ≤ k by omega)

/- HOL4: ∀xs bound n ds used ys n1 ds1 used1.
    EVERY (λx. bump x 0 ≤ n) xs ∧ lift_state_fresh (n,ds,used) ∧
    choose_names bound xs (n,ds,used) = (ys,n1,ds1,used1) ⇒
    lift_state_fresh (n1,ds1,used1) ∧ n ≤ n1 ∧ ds1 = ds ∧
    LENGTH ys = LENGTH xs ∧ ALL_DISTINCT ys ∧
    FDOM used1 = FDOM used ∪ set xs ∪ set ys ∧
    (∀y. MEM y ys ⇒ FLOOKUP used y = NONE) ∧
    LIST_REL (λx y. x = y ∧ FLOOKUP bound y = NONE ∨ ∃k. n ≤ k ∧ y = make_name k)
      xs ys -/
theorem choose_names_fresh : ∀ xs bound n ds used ys n1 ds1 used1,
    EVERY (fun x => bump x 0 ≤ n) xs ∧ lift_state_fresh (n,ds,used) ∧
    choose_names bound xs (n,ds,used) = (ys,n1,ds1,used1) →
    lift_state_fresh (n1,ds1,used1) ∧ n ≤ n1 ∧ ds1 = ds ∧
    LENGTH ys = LENGTH xs ∧ ALL_DISTINCT ys ∧
    FDOM used1 = UNION (UNION (FDOM used) (LIST_TO_SET xs)) (LIST_TO_SET ys) ∧
    (∀ y, MEM y ys → FLOOKUP used y = none) ∧
    LIST_REL (fun x y => (x = y ∧ FLOOKUP bound y = none) ∨
      ∃ k, n ≤ k ∧ y = make_name k) xs ys := by
  intro xs
  induction xs with
  | nil =>
    rintro b n ds u ys m es v ⟨_,hf,h⟩
    cases h
    refine ⟨hf,Nat.le_refl _,rfl,rfl,True.intro,?_,by simp,True.intro⟩
    funext x
    simp [UNION,LIST_TO_SET]
  | cons x xs ih =>
    rintro b n ds u ys l gs r ⟨ha,hf,h⟩
    obtain ⟨y,m,es,v,hy⟩ : ∃ y m es v, choose_name b x (n,ds,u) = (y,m,es,v) := ⟨_,_,_,_,rfl⟩
    obtain ⟨zs,k,fs,w,hz⟩ : ∃ zs k fs w, choose_names b xs (m,es,v) = (zs,k,fs,w) := ⟨_,_,_,_,rfl⟩
    simp only [choose_names,hy,hz] at h
    cases h
    obtain ⟨hle,hds,huy,hv,hfr⟩ := choose_name_fresh ⟨ha.1,hf,hy⟩
    have tail : EVERY (fun a => bump a 0 ≤ m) xs := by
      have mono : ∀ xs, EVERY (fun a => bump a 0 ≤ n) xs → EVERY (fun a => bump a 0 ≤ m) xs := by
        intro ls
        induction ls with
        | nil => intro; trivial
        | cons a ls hi => exact fun hn => ⟨Nat.le_trans hn.1 hle,hi hn.2⟩
      exact mono xs ha.2
    obtain ⟨hfinal,hm,hfs,hl,hd,hw,hfresh,hrel⟩ :=
      ih _ _ _ _ _ _ _ _ ⟨tail,hfr,hz⟩
    have skip : ∀ z, MEM z zs → z ≠ y ∧ FLOOKUP u z = none := by
      intro z hz
      have hu := hfresh z hz
      rw [hv] at hu
      by_cases ey : z = y
      · simp [FLOOKUP,FUPDATE,ey] at hu
      refine ⟨ey,?_⟩
      by_cases ex : z = x
      · subst z; simp [FLOOKUP,FUPDATE,ey] at hu
      · simpa [FLOOKUP,FUPDATE,ey,ex] using hu
    refine ⟨hfinal,Nat.le_trans hle hm,hfs.trans hds,congrArg Nat.succ hl,
      ⟨fun h => (skip _ h).1 rfl,hd⟩,?_,?_,?_,?_⟩
    · rw [hw,hv]
      funext z
      by_cases ez : z = y <;> by_cases ex : z = x <;>
        simp [UNION,LIST_TO_SET,FDOM,FUPDATE,ez,ex] <;> grind
    · intro z ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact huy
      · exact (skip _ ha).2
    · simp only [choose_name] at hy
      split at hy
      · rename_i hp
        cases hy
        exact .inl ⟨rfl,hp.2⟩
      · cases hy
        exact .inr ⟨n,Nat.le_refl _,rfl⟩
    · have weaken : ∀ as bs, LIST_REL (fun a z => (a = z ∧ FLOOKUP b z = none) ∨
          ∃ k, m ≤ k ∧ z = make_name k) as bs →
          LIST_REL (fun a z => (a = z ∧ FLOOKUP b z = none) ∨
          ∃ k, n ≤ k ∧ z = make_name k) as bs := by
        intro as
        induction as with
        | nil => intro bs hh; cases bs <;> exact hh
        | cons a as hi =>
          rintro (_|⟨z,bs⟩) hh
          · cases hh
          refine ⟨?_,hi _ hh.2⟩
          rcases hh.1 with hh|⟨k,hk,hz⟩
          · exact .inl hh
          · exact .inr ⟨k,Nat.le_trans hle hk,hz⟩
      exact weaken _ _ hrel

/- HOL4: annotate_exp t e = (tree,n,fvs) ⇒
  lift_state_fresh (bump_pat n p,[],bind_all (pat_bindings p) fvs) -/
theorem initial_let_state_fresh : annotate_exp t e = (tree,n,fvs) →
  lift_state_fresh (bump_pat n p,[],bind_all (pat_bindings p) fvs) := by
  intro h
  apply bind_all_state_fresh
  constructor
  · intro x hx
    exact Nat.le_trans (annotate_free_name_bound.1 _ _ _ _ _ _ ⟨h,hx⟩) (bump_patterns_le.1 _ _)
  · have all : ∀ xs : List varN, (∀ x, MEM x xs → bump x 0 ≤ bump_pat n p) →
        EVERY (fun x => bump x 0 ≤ bump_pat n p) xs := by
      intro xs
      induction xs with
      | nil => intro; trivial
      | cons x xs ih =>
        intro hu
        exact ⟨hu x List.mem_cons_self,ih (fun y hy => hu y (List.mem_cons_of_mem x hy))⟩
    exact all _ (bump_pattern_names.1 _ _)

/- HOL4: EVERY (λname. bump name 0 ≤ n) names ∧ lift_state_fresh (n,ds,used) ∧
  choose_names bound names (n,ds,used) = (names',n1,ds1,used1) ∧
  (∀name. name ∈ source_names ⇒ bump name 0 ≤ n) ∧
  (∀original mapped. FLOOKUP ren original = SOME mapped ∧ mapped ≠ original ⇒
    mapped ∉ source_names) ⇒
  ∀original mapped.
    FLOOKUP (ren |++ ZIP (names,names')) original = SOME mapped ∧ mapped ≠ original ⇒
    mapped ∉ source_names -/
theorem choose_names_renaming_hygiene (source_names : set varN) :
  EVERY (fun name => bump name 0 ≤ n) names ∧ lift_state_fresh (n,ds,used) ∧
  choose_names bound names (n,ds,used) = (names',n1,ds1,used1) ∧
  (∀ name, source_names name → bump name 0 ≤ n) ∧
  (∀ original mapped, FLOOKUP ren original = some mapped ∧ mapped ≠ original →
    ¬ source_names mapped) →
  ∀ original mapped,
    FLOOKUP (FUPDATE_LIST ren (ZIP (names,names'))) original = some mapped ∧ mapped ≠ original →
    ¬ source_names mapped := by
  rintro ⟨ha,hf,hc,hs,hr⟩
  have hl : LIST_REL (fun x y => (x = y ∧ FLOOKUP bound y = none) ∨ ∃ k, n ≤ k ∧ y = make_name k) names names' := ( choose_names_fresh _ _ _ _ _ _ _ _ _ ⟨ha,hf,hc⟩).2.2.2.2.2.2.2
  clear ha hf hc
  induction names generalizing names' ren with
  | nil => cases names' <;> simpa [ZIP,FUPDATE_LIST] using hr
  | cons x xs ih =>
    cases names' with
    | nil => cases hl
    | cons y ys =>
      simp only [ZIP,FUPDATE_LIST,List.foldl_cons]
      refine ih (ren := FUPDATE ren (x,y)) (names' := ys) ?_ hl.2
      rintro a b ⟨he,hn⟩ hb
      by_cases hx : a = x
      · subst a
        simp [FLOOKUP,FUPDATE] at he
        subst b
        rcases hl.1 with ⟨rfl,_⟩|⟨k,hk,rfl⟩
        · exact hn rfl
        · exact bump_make_name (Nat.le_trans (hs _ hb) hk) rfl
      · exact hr _ _ ⟨by simpa [FLOOKUP,FUPDATE,hx] using he,hn⟩ hb

/- HOL4: ∀funs name. MEM name (MAP FST funs) ⇒ name ∈ exp_names_funs funs -/
theorem recursive_names_all_names : ∀ funs name, MEM name (MAP Prod.fst funs) → name ∈ exp_names_funs funs := by
  intro fs
  induction fs with
  | nil => simp
  | cons p fs ih =>
    rcases p with ⟨f,x,b⟩
    intro y hy
    change exp_names_funs _ _
    rw [exp_names_funs]
    rcases List.mem_cons.mp hy with rfl|h
    · exact .inl rfl
    · exact .inr (.inr (.inr (ih _ h)))

/- HOL4: annotate_funs t funs = (trees,n,fvs) ∧
  EVERY (λ(f,x,e). source_dce$no_Open e) funs ⇒
  lift_state_fresh (n,[],bind_all (MAP FST funs) fvs) -/
theorem initial_letrec_state_fresh : annotate_funs t funs = (trees,n,fvs) ∧
  EVERY (fun (f,x,e) => source_dce.no_Open e) funs →
  lift_state_fresh (n,[],bind_all (MAP Prod.fst funs) fvs) := by
  intro h
  apply bind_all_state_fresh
  constructor
  · intro x hx
    exact annotate_free_name_bound.2.2.2 _ _ _ _ _ _ ⟨h.1,hx⟩
  · have all : ∀ xs : List varN, (∀ x, MEM x xs → bump x 0 ≤ n) →
        EVERY (fun x => bump x 0 ≤ n) xs := by
      intro xs
      induction xs with
      | nil => intro; trivial
      | cons x xs ih =>
        intro hu
        exact ⟨hu x List.mem_cons_self,ih (fun y hy => hu y (List.mem_cons_of_mem x hy))⟩
    exact all _ (fun x hx => annotate_all_name_bound.2.2.2 _ _ _ _ _ _ ⟨h.1,h.2,recursive_names_all_names _ _ hx⟩)

/- HOL4: tree_names_bounded limit (Lift e fvs value children) ⇔
  (∀x. x ∈ exp_names e ⇒ bump x 0 ≤ limit) ∧
  EVERY (tree_names_bounded limit) children -/
theorem tree_names_bounded_Lift : tree_names_bounded limit (Lift e fvs value children) ↔
  (∀ x, x ∈ exp_names e → bump x 0 ≤ limit) ∧
  EVERY (tree_names_bounded limit) children := by
  let Q := tree_names_bounded limit
  let P : lift_tree → Prop := fun
    | Lift a _ _ xs => (∀ x, exp_names a x → bump x 0 ≤ limit) ∧ EVERY Q xs
  have mapP : ∀ (R S : lift_tree → Prop), (∀ a, R a → S a) →
      ∀ xs, EVERY R xs → EVERY S xs := by
    intro R S h xs
    induction xs with
    | nil => intro; trivial
    | cons x xs ih => exact fun hx => ⟨h _ hx.1,ih hx.2⟩
  have back : ∀ a, P a → Q a := by
    rintro ⟨a,f,b,xs⟩ h R hr
    exact hr _ _ _ _ ⟨h.1,mapP Q R (fun _ hh => hh R hr) xs h.2⟩
  constructor
  · intro h
    exact h P (fun _ _ _ xs hh => ⟨hh.1,mapP P Q back xs hh.2⟩)
  · exact back (Lift e fvs value children)

/- HOL4: lift_state_extends st st1 ⇒ FST st ≤ FST st1 -/
theorem lift_state_extends_counter : lift_state_extends st st1 → Prod.fst st ≤ Prod.fst st1 := by
  exact fun h => h.1

/- HOL4: (∀t e tree n fvs m.
    annotate_exp t e = (tree,n,fvs) ∧ (∀x. x ∈ exp_names e ⇒ bump x 0 ≤ m) ⇒
    tree_names_bounded m tree) ∧
  (∀t es trees n fvs m.
    annotate_exps t es = (trees,n,fvs) ∧
    (∀x. x ∈ exp_names_exps es ⇒ bump x 0 ≤ m) ⇒
    EVERY (tree_names_bounded m) trees) ∧
  (∀t pes trees n fvs m.
    annotate_pes t pes = (trees,n,fvs) ∧
    (∀x. x ∈ exp_names_pes pes ⇒ bump x 0 ≤ m) ⇒
    EVERY (tree_names_bounded m) trees) ∧
  (∀t funs trees n fvs m.
    annotate_funs t funs = (trees,n,fvs) ∧
    (∀x. x ∈ exp_names_funs funs ⇒ bump x 0 ≤ m) ⇒
    EVERY (tree_names_bounded m) trees) -/
theorem annotate_tree_names_within : (∀ t e tree n fvs m,
    annotate_exp t e = (tree,n,fvs) ∧ (∀ x, x ∈ exp_names e → bump x 0 ≤ m) →
    tree_names_bounded m tree) ∧
  (∀ t es trees n fvs m,
    annotate_exps t es = (trees,n,fvs) ∧
    (∀ x, x ∈ exp_names_exps es → bump x 0 ≤ m) →
    EVERY (tree_names_bounded m) trees) ∧
  (∀ t pes trees n fvs m,
    annotate_pes t pes = (trees,n,fvs) ∧
    (∀ x, x ∈ exp_names_pes pes → bump x 0 ≤ m) →
    EVERY (tree_names_bounded m) trees) ∧
  (∀ t funs trees n fvs m,
    annotate_funs t funs = (trees,n,fvs) ∧
    (∀ x, x ∈ exp_names_funs funs → bump x 0 ≤ m) →
    EVERY (tree_names_bounded m) trees) := by
  suffices h : ∀ t, (∀ e tree n fvs m,
      annotate_exp t e = (tree,n,fvs) ∧ (∀ x, x ∈ exp_names e → bump x 0 ≤ m) →
      tree_names_bounded m tree) ∧
      (∀ pes trees n fvs m,
      annotate_pes t pes = (trees,n,fvs) ∧
      (∀ x, x ∈ exp_names_pes pes → bump x 0 ≤ m) →
      EVERY (tree_names_bounded m) trees) ∧
      (∀ funs trees n fvs m,
      annotate_funs t funs = (trees,n,fvs) ∧
      (∀ x, x ∈ exp_names_funs funs → bump x 0 ≤ m) →
      EVERY (tree_names_bounded m) trees) ∧
      (∀ es trees n fvs m,
      annotate_exps t es = (trees,n,fvs) ∧
      (∀ x, x ∈ exp_names_exps es → bump x 0 ≤ m) →
      EVERY (tree_names_bounded m) trees) by
    exact ⟨fun t => (h t).1,fun t => (h t).2.2.2,fun t => (h t).2.1,fun t => (h t).2.2.1⟩
  intro t
  apply annotate_exp.mutual_induct t
  · rintro l _ _ _ m' ⟨he,h⟩
    rw [annotate_exp] at he
    cases he
    rw [tree_names_bounded_Lift]
    refine ⟨h,?_⟩
    trivial
  · rintro c es a n u ha i _ _ _ m' ⟨he,h⟩
    rw [annotate_exp, ha] at he
    cases he
    rw [tree_names_bounded_Lift]
    refine ⟨h,?_⟩
    rw [exp_names] at h
    exact i _ _ _ _ ⟨ha,h⟩
  · rintro f e a n u ha i _ _ _ m' ⟨he,h⟩
    rw [annotate_exp, ha] at he
    cases he
    rw [tree_names_bounded_Lift]
    refine ⟨h,?_⟩
    rw [exp_names] at h
    exact ⟨i _ _ _ _ ⟨ha,fun x hx => h x (.inr hx)⟩,True.intro⟩
  · rintro fs e a n u ha b m v hb i j _ _ _ m' ⟨he,h⟩
    rw [annotate_exp, ha, hb] at he
    cases he
    rw [tree_names_bounded_Lift]
    refine ⟨h,?_⟩
    rw [exp_names] at h
    exact ⟨j _ _ _ _ ⟨hb,fun x hx => h x (.inr hx)⟩,i _ _ _ _ ⟨ha,fun x hx => h x (.inl hx)⟩⟩
  · rintro id s n h _ _ _ m' ⟨he,h⟩
    cases id <;> simp only [annotate_exp,Prod.mk.injEq] at he <;>
      rw [← he.1,tree_names_bounded_Lift] <;> exact ⟨h,True.intro⟩
  · rintro o es a n u ha i _ _ _ m' ⟨he,h⟩
    rw [annotate_exp, ha] at he
    cases he
    rw [tree_names_bounded_Lift]
    refine ⟨h,?_⟩
    rw [exp_names] at h
    exact i _ _ _ _ ⟨ha,h⟩
  · rintro l e d a n u ha b m v hb i j _ _ _ m' ⟨he,h⟩
    rw [annotate_exp, ha, hb] at he
    cases he
    rw [tree_names_bounded_Lift]
    refine ⟨h,?_⟩
    rw [exp_names] at h
    exact ⟨i _ _ _ _ ⟨ha,fun x hx => h x (.inl hx)⟩,j _ _ _ _ ⟨hb,fun x hx => h x (.inr hx)⟩,True.intro⟩
  · rintro e d g a n u ha b m v hb c k w hc i j r _ _ _ m' ⟨he,h⟩
    rw [annotate_exp, ha, hb, hc] at he
    cases he
    rw [tree_names_bounded_Lift]
    refine ⟨h,?_⟩
    rw [exp_names] at h
    exact ⟨i _ _ _ _ ⟨ha,fun x hx => h x (.inl (.inl hx))⟩,j _ _ _ _ ⟨hb,fun x hx => h x (.inl (.inr hx))⟩,r _ _ _ _ ⟨hc,fun x hx => h x (.inr hx)⟩,True.intro⟩
  · rintro o e d a n u ha b m v hb i j _ _ _ m' ⟨he,h⟩
    rw [annotate_exp, ha, hb] at he
    cases he
    rw [tree_names_bounded_Lift]
    refine ⟨h,?_⟩
    cases o <;> rw [exp_names] at h
    · exact ⟨i _ _ _ _ ⟨ha,fun x hx => h x (.inl hx)⟩,j _ _ _ _ ⟨hb,fun x hx => h x (.inr hx)⟩,True.intro⟩
    · exact ⟨i _ _ _ _ ⟨ha,fun x hx => h x (.inr (.inl hx))⟩,j _ _ _ _ ⟨hb,fun x hx => h x (.inr (.inr hx))⟩,True.intro⟩
  · rintro e a n u ha i _ _ _ m' ⟨he,h⟩
    rw [annotate_exp, ha] at he
    cases he
    rw [tree_names_bounded_Lift]
    refine ⟨h,?_⟩
    rw [exp_names] at h
    exact ⟨i _ _ _ _ ⟨ha,h⟩,True.intro⟩
  · rintro e ps a n u ha b m v hb i j _ _ _ m' ⟨he,h⟩
    rw [annotate_exp, ha, hb] at he
    cases he
    rw [tree_names_bounded_Lift]
    refine ⟨h,?_⟩
    rw [exp_names] at h
    exact ⟨i _ _ _ _ ⟨ha,fun x hx => h x (.inl hx)⟩,j _ _ _ _ ⟨hb,fun x hx => h x (.inr hx)⟩⟩
  · rintro e ps a n u ha b m v hb i j _ _ _ m' ⟨he,h⟩
    rw [annotate_exp, ha, hb] at he
    cases he
    rw [tree_names_bounded_Lift]
    refine ⟨h,?_⟩
    rw [exp_names] at h
    exact ⟨i _ _ _ _ ⟨ha,fun x hx => h x (.inl hx)⟩,j _ _ _ _ ⟨hb,fun x hx => h x (.inr hx)⟩⟩
  · rintro e d i _ _ _ m' ⟨he,h⟩
    rw [annotate_exp] at he
    rw [exp_names] at h
    exact i _ _ _ _ ⟨he,h⟩
  · rintro e d i _ _ _ m' ⟨he,h⟩
    rw [annotate_exp] at he
    rw [exp_names] at h
    exact i _ _ _ _ ⟨he,h⟩
  · rintro e sa a n u ha i _ _ _ m' ⟨he,h⟩
    rw [annotate_exp, ha] at he
    cases he
    rw [tree_names_bounded_Lift]
    refine ⟨h,?_⟩
    rw [exp_names] at h
    exact ⟨i _ _ _ _ ⟨ha,h⟩,True.intro⟩
  · rintro p e _ _ _ m' ⟨he,h⟩
    rw [annotate_exp] at he
    cases he
    rw [tree_names_bounded_Lift]
    refine ⟨h,?_⟩
    trivial
  · rintro _ _ _ m' ⟨he,h⟩
    rw [annotate_pes] at he
    cases he
    trivial
  · rintro p e ps a n u ha b m v hb i j _ _ _ m' ⟨he,h⟩
    rw [annotate_pes, ha, hb] at he
    cases he
    rw [exp_names_pes] at h
    exact ⟨i _ _ _ _ ⟨ha,fun x hx => h x (.inl (.inr hx))⟩,j _ _ _ _ ⟨hb,fun x hx => h x (.inr hx)⟩⟩
  · rintro _ _ _ m' ⟨he,h⟩
    rw [annotate_exps] at he
    cases he
    trivial
  · rintro e a n u ha i _ _ _ m' ⟨he,h⟩
    rw [annotate_exps, ha] at he
    simp only [if_true] at he
    cases he
    rw [exp_names_exps] at h
    exact ⟨i _ _ _ _ ⟨ha,fun x hx => h x (.inl hx)⟩,True.intro⟩
  · rintro e es a n u ha hn b m v hb i j _ _ _ m' ⟨he,h⟩
    simp only [annotate_exps, ha, if_neg hn, hb] at he
    cases he
    rw [exp_names_exps] at h
    exact ⟨i _ _ _ _ ⟨ha,fun x hx => h x (.inl hx)⟩,j _ _ _ _ ⟨hb,fun x hx => h x (.inr hx)⟩⟩
  · rintro _ _ _ m' ⟨he,h⟩
    rw [annotate_funs] at he
    cases he
    trivial
  · rintro f y e fs a n u ha b m v hb i j _ _ _ m' ⟨he,h⟩
    rw [annotate_funs, ha, hb] at he
    cases he
    rw [exp_names_funs] at h
    exact ⟨i _ _ _ _ ⟨ha,fun x hx => h x (.inr (.inr (.inl hx)))⟩,j _ _ _ _ ⟨hb,fun x hx => h x (.inr (.inr (.inr hx)))⟩⟩

/- HOL4: (∀t e tree n fvs.
    annotate_exp t e = (tree,n,fvs) ∧ source_dce$no_Open e ⇒
    tree_names_bounded n tree) ∧
  (∀t es trees n fvs.
    annotate_exps t es = (trees,n,fvs) ∧ EVERY source_dce$no_Open es ⇒
    EVERY (tree_names_bounded n) trees) ∧
  (∀t pes trees n fvs.
    annotate_pes t pes = (trees,n,fvs) ∧
    EVERY (λ(p,e). source_dce$no_Open e) pes ⇒
    EVERY (tree_names_bounded n) trees) ∧
  (∀t funs trees n fvs.
    annotate_funs t funs = (trees,n,fvs) ∧
    EVERY (λ(f,x,e). source_dce$no_Open e) funs ⇒
    EVERY (tree_names_bounded n) trees) -/
theorem annotate_tree_names_bounded : (∀ t e tree n fvs,
    annotate_exp t e = (tree,n,fvs) ∧ source_dce.no_Open e →
    tree_names_bounded n tree) ∧
  (∀ t es trees n fvs,
    annotate_exps t es = (trees,n,fvs) ∧ EVERY source_dce.no_Open es →
    EVERY (tree_names_bounded n) trees) ∧
  (∀ t pes trees n fvs,
    annotate_pes t pes = (trees,n,fvs) ∧
    EVERY (fun (p,e) => source_dce.no_Open e) pes →
    EVERY (tree_names_bounded n) trees) ∧
  (∀ t funs trees n fvs,
    annotate_funs t funs = (trees,n,fvs) ∧
    EVERY (fun (f,x,e) => source_dce.no_Open e) funs →
    EVERY (tree_names_bounded n) trees) := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro t e a n f ⟨ha,ho⟩
    exact annotate_tree_names_within.1 _ _ _ _ _ _ ⟨ha,fun x hx =>
      annotate_all_name_bound.1 _ _ _ _ _ _ ⟨ha,ho,hx⟩⟩
  · rintro t e a n f ⟨ha,ho⟩
    exact annotate_tree_names_within.2.1 _ _ _ _ _ _ ⟨ha,fun x hx =>
      annotate_all_name_bound.2.1 _ _ _ _ _ _ ⟨ha,ho,hx⟩⟩
  · rintro t e a n f ⟨ha,ho⟩
    exact annotate_tree_names_within.2.2.1 _ _ _ _ _ _ ⟨ha,fun x hx =>
      annotate_all_name_bound.2.2.1 _ _ _ _ _ _ ⟨ha,ho,hx⟩⟩
  · rintro t e a n f ⟨ha,ho⟩
    exact annotate_tree_names_within.2.2.2 _ _ _ _ _ _ ⟨ha,fun x hx =>
      annotate_all_name_bound.2.2.2 _ _ _ _ _ _ ⟨ha,ho,hx⟩⟩

theorem _root_.Aux.M8PartA.alook_none {α β : Type} {l : List (α × β)} {x : α} :
    ALOOKUP l x = none ↔ x ∉ l.map Prod.fst := by
  induction l with
  | nil => simp [ALOOKUP]
  | cons p l ih =>
    rcases p with ⟨a,b⟩
    by_cases h : a = x
    · simp [ALOOKUP,h]
    · simp [ALOOKUP,h,Ne.symm h,ih]

theorem _root_.Aux.M8PartA.alook_rel {γ α β : Type} {R : α → β → Prop} {xs : List (γ × α)} {ys : List (γ × β)}
    (h : LIST_REL (fun x y => x.1 = y.1 ∧ R x.2 y.2) xs ys) (z : γ) :
    OPTREL R (ALOOKUP xs z) (ALOOKUP ys z) := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => trivial
    | cons => cases h
  | cons p xs ih =>
    cases ys with
    | nil => cases h
    | cons q ys =>
      rcases p with ⟨a,b⟩
      rcases q with ⟨c,d⟩
      obtain ⟨⟨rfl,hr⟩,ht⟩ := h
      by_cases h : a = z
      · simpa [ALOOKUP,h,OPTREL] using hr
      · simpa [ALOOKUP,h] using ih ht

theorem _root_.Aux.M8PartA.rel_names {γ α β : Type} {R : α → β → Prop} {xs : List (γ × α)} {ys : List (γ × β)}
    (h : LIST_REL (fun x y => x.1 = y.1 ∧ R x.2 y.2) xs ys) : ys.map Prod.fst = xs.map Prod.fst := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons => cases h
  | cons p xs ih =>
    cases ys with
    | nil => cases h
    | cons q ys => simp [ih h.2,h.1.1]

theorem _root_.Aux.M8PartA.bind_short {α β γ : Type} (l : List (β × γ)) (e : «namespace» α β γ) (x : β) :
    nsLookup (nsBindList l e) (Short x) = (ALOOKUP l x).or (nsLookup e (Short x)) := by
  rw [namespaceProps.nsBindList_short_lookup]
  cases ALOOKUP l x <;> rfl

theorem _root_.Aux.M8PartA.optrel_or {α β : Type} {R : α → β → Prop} {a c : Option α} {b d : Option β}
    (h : OPTREL R a b) (k : a = none → b = none → OPTREL R c d) : OPTREL R (a.or c) (b.or d) := by
  cases a <;> cases b <;> simp_all [OPTREL]

theorem _root_.Aux.M8PartA.dom_delete {α : Type} {xs : List mlstring} {f : fmap mlstring α} {x : mlstring} :
    FDOM (delete_all xs f) x ↔ FDOM f x ∧ x ∉ xs := by
  rw [delete_all_domain]; rfl

/- HOL4: LIST_REL (λ(x,v) (y,w). x = y ∧ R v w) bindings bindings' ∧
  lift_env_rel R (delete_all (MAP FST bindings) fvs) ren env env' ∧
  (∀x y. x ∈ FDOM fvs ∧ ¬MEM x (MAP FST bindings) ∧
          MEM y (MAP FST bindings) ⇒
    rename_var ren (Short x) ≠ (Short y:(mlstring,mlstring) id)) ⇒
  lift_env_rel R fvs (delete_all (MAP FST bindings) ren)
    (env with v := nsBindList bindings env.v)
    (env' with v := nsBindList bindings' env'.v) -/
theorem lift_env_rel_bindings {α : Type} (R : v → α → Prop)
    (bindings : List (varN × v)) (bindings' : List (varN × α))
    (fvs : Names) (ren : Ren) (env : EnvV) (env' : sem_env α) :
  LIST_REL (fun x y => x.1 = y.1 ∧ R x.2 y.2) bindings bindings' ∧
  lift_env_rel R (delete_all (bindings.map Prod.fst) fvs) ren env env' ∧
  (∀ x y, FDOM fvs x ∧ ¬ MEM x (bindings.map Prod.fst) ∧ MEM y (bindings.map Prod.fst) →
    rename_var ren (Short x) ≠ Short y) →
  lift_env_rel R fvs (delete_all (bindings.map Prod.fst) ren)
    {env with v := nsBindList bindings env.v}
    {env' with v := nsBindList bindings' env'.v} := by
  rintro ⟨hb,⟨hc,hl,hs⟩,hn⟩
  refine ⟨hc,?_,?_⟩
  · intro m i
    simp only [namespaceProps.nsBindList_long_lookup]
    exact hl m i
  · intro x hx
    have hr := Aux.M8PartA.alook_rel hb
    have hd : rename_var (delete_all (bindings.map Prod.fst) ren) (Short x) =
        if x ∈ bindings.map Prod.fst then (Short x : IdN) else rename_var ren (Short x) := by
      simp only [rename_var,delete_all_lookup]
      split <;> rfl
    rw [hd]
    split
    · rename_i hm
      simp only [Aux.M8PartA.bind_short]
      apply Aux.M8PartA.optrel_or (hr x)
      intro h
      exact absurd hm (Aux.M8PartA.alook_none.mp h)
    · rename_i hm
      have hh := hs x (Aux.M8PartA.dom_delete.mpr ⟨hx,hm⟩)
      obtain ⟨y,hy⟩ : ∃ y, rename_var ren (Short x) = Short y := ⟨_,rfl⟩
      rw [hy] at hh ⊢
      have hym : y ∉ bindings.map Prod.fst := fun h => hn x y ⟨hx,hm,h⟩ hy
      simp only [Aux.M8PartA.bind_short]
      rw [Aux.M8PartA.alook_none.mpr hm,Aux.M8PartA.alook_none.mpr (by rwa [Aux.M8PartA.rel_names hb])]
      exact hh

/- HOL4: lower_exp mode bound ren st (Lift (Fun x e) fvs value [body]) =
    let (e',st') = lift_function_body bound ren st x body in
      (Fun x e',st') -/
theorem lower_function_body :
  lower_exp mode bound ren st (Lift (Fun x e) fvs value [body]) =
    let r := lift_function_body bound ren st x body
    (Fun x (r.1), r.2) := by
  rw [lower_exp]
  rfl

/- HOL4: annotate_exp t e = (tree,limit,captures) ∧ is_Fun (tree_exp tree) ∧
  lower_exp mode bound ren st tree = (compiled,st') ⇒
  ∃arg body body'. tree_exp tree = Fun arg body ∧ compiled = Fun arg body' -/
theorem lower_annotated_function_shape : annotate_exp t e = (tree,limit,captures) ∧ is_Fun (tree_exp tree) ∧
  lower_exp mode bound ren st tree = (compiled,st') →
  ∃ arg body body', tree_exp tree = Fun arg body ∧ compiled = Fun arg body' := by
  rintro ⟨ha,hf,he⟩
  have sh : ∀ e tree n f, annotate_exp t e = (tree,n,f) → is_Fun (tree_exp tree) →
      ∃ x b u v a, tree = Lift (Fun x b) u v [a] := by
    intro e
    induction e using (_root_.measure (sizeOf : exp → Nat)).wf.induction with
    | h e ih =>
      intro tree n f ha hf
      cases e with
      | Tannot e ty =>
        rw [annotate_exp] at ha
        exact ih e (show sizeOf e < sizeOf (Tannot e ty) by simp <;> omega) _ _ _ ha hf
      | Lannot e l =>
        rw [annotate_exp] at ha
        exact ih e (show sizeOf e < sizeOf (Lannot e l) by simp <;> omega) _ _ _ ha hf
      | Fun x b =>
        simp only [annotate_exp,Prod.mk.injEq] at ha
        exact ⟨_,_,_,_,_,ha.1.symm⟩
      | Ident i =>
        cases i <;> simp only [annotate_exp,Prod.mk.injEq] at ha <;>
          rw [← ha.1] at hf <;> simp [tree_exp,is_Fun] at hf
      | _ =>
        simp only [annotate_exp,Prod.mk.injEq] at ha
        rw [← ha.1] at hf
        simp [tree_exp,is_Fun] at hf
  obtain ⟨x,b,u,v,a,rfl⟩ := sh _ _ _ _ ha hf
  rw [lower_function_body] at he
  cases he
  exact ⟨_,_,_,rfl,rfl⟩

/- HOL4: lift_function_body bound ren st x body = (e,st') ⇒
  lift_state_extends st st' -/
theorem lift_function_body_state_extends : lift_function_body bound ren st x body = (e,st') →
  lift_state_extends st st' := by
  intro h
  unfold lift_function_body at h
  split at h
  · exact lift_exp_state_extends.2.1 _ _ _ _ _ _ _ h
  · exact lift_exp_state_extends.1 _ _ _ _ _ _ _ h

/- HOL4: lift_function_body bound ren st x tree = (e,st') ∧ tree_constructors c tree ⇒
  check_exp_constructors c e -/
theorem lift_function_body_constructors : lift_function_body bound ren st x tree = (e,st') ∧ tree_constructors c tree →
  check_exp_constructors c e := by
  rintro ⟨h,hc⟩
  unfold lift_function_body at h
  split at h
  · exact lift_exp_constructors.2.1 _ _ _ _ _ _ _ _ ⟨h,hc⟩
  · exact lift_exp_constructors.1 _ _ _ _ _ _ _ _ ⟨h,hc⟩

/- HOL4: ∀ds env target.
    lift_decs_env s ds env target ⇒
    ∃delta. evaluate_decs s env ds = (s,Rval delta) ∧
      target = extend_dec_env delta env -/
theorem lift_decs_env_evaluates : ∀ ds env target,
    lift_decs_env s ds env target →
    ∃ delta, evaluate_decs s env ds = (s,Rval delta) ∧
      target = extend_dec_env delta env := by
  intro ds
  induction ds with
  | nil =>
    intro env target h
    rw [lift_decs_env] at h
    subst target
    refine ⟨_,evaluate_decs.eq_1 _ _,?_⟩
    simp [extend_dec_env,(namespaceProps.nsAppend_nsEmpty _).2]
  | cons d ds ih =>
    intro env target h
    rw [lift_decs_env] at h
    obtain ⟨a,ha,ht⟩ := h
    cases ds with
    | nil => exact ⟨_,ha,by simpa [lift_decs_env] using ht⟩
    | cons e ds =>
      obtain ⟨b,hb,rfl⟩ := ih _ _ ht
      refine ⟨extend_dec_env b a,?_,extend_dec_env_assoc _ _ _⟩
      rw [evaluate_decs,ha]
      have hf : evalSem.fix_clock s (s,(Rval a : result _ v)) = (s,Rval a) := by simp [evalSem.fix_clock]
      rw [hf]
      simp only [hb]
      rfl

/- HOL4: lift_decs_env (s:'ffi evalSem$state) (REVERSE ds) env target ⇒
  evaluate_decs s env [make_local ds d] = evaluate_decs s target [d] -/
theorem make_local_evaluates : lift_decs_env (s: evalSem.state ffi) (REVERSE ds) env target →
  evaluate_decs s env [make_local ds d] = evaluate_decs s target [d] := by
  intro h
  cases ds with
  | nil =>
    simp [lift_decs_env,REVERSE] at h
    subst target
    simp [make_local]
  | cons d' ds =>
    obtain ⟨a,ha,rfl⟩ := lift_decs_env_evaluates _ _ _ h
    simp only [make_local,List.cons_ne_nil,if_false]
    rw [evaluate_decs]
    unfold REVERSE at ha
    rw [ha]
    simp [evalSem.fix_clock]

/- HOL4: lift_result_rel success_rel R r r' ⇔
    (∃x y. r = Rval x ∧ r' = Rval y ∧ success_rel x y) ∨
    (∃x y. r = Rerr (Rraise x) ∧ r' = Rerr (Rraise y) ∧ R x y) ∨
    (∃a. r = Rerr (Rabort a) ∧ r' = Rerr (Rabort a)) -/
theorem lift_result_rel_cases : lift_result_rel success_rel R r r' ↔
    (∃ x y, r = Rval x ∧ r' = Rval y ∧ success_rel x y) ∨
    (∃ x y, r = Rerr (Rraise x) ∧ r' = Rerr (Rraise y) ∧ R x y) ∨
    (∃ a, r = Rerr (Rabort a) ∧ r' = Rerr (Rabort a)) := by
  cases r with
  | Rval x => cases r' <;> simp [lift_result_rel]
  | Rerr e =>
      cases r' with
      | Rval y => cases e <;> simp [lift_result_rel]
      | Rerr e' => cases e <;> cases e' <;> simp [lift_result_rel, eq_comm]

/- HOL4: lift_state_rel R D s s' ⇒
  lift_state_rel R D (dec_clock s) (dec_clock s') -/
theorem lift_state_rel_dec_clock : lift_state_rel R D s s' →
  lift_state_rel R D (dec_clock s) (dec_clock s') := by
  intro h
  exact ⟨congrArg (fun n => n - 1) h.1, h.2⟩

/- HOL4: lift_value_rel C E v v' ⇒ (v = Boolv b ⇔ v' = Boolv b) -/
theorem lift_value_rel_bool (C : VR) (E : EnvV → EnvV → Prop) (a a' : v) (b : Prop) :
  lift_value_rel C E a a' → (a = Boolv b ↔ a' = Boolv b) := by
  intro h
  apply h (fun x y => x = Boolv b ↔ y = Boolv b)
  · intro; rfl
  · intros; rfl
  · intro c xs ys hr
    cases xs <;> cases ys <;> simp [LIST_REL] at hr <;> unfold Boolv <;> split <;> simp
  all_goals intros; unfold Boolv; split <;> simp

/- HOL4: LIST_REL (lift_value_rel C E) vs vs' ⇒
  OPTREL (lift_value_rel C E)
    (build_conv c cn vs) (build_conv c cn vs') -/
theorem lift_value_rel_build_conv (C : VR) (E : EnvV → EnvV → Prop)
    (vs vs' : List v) (c : CEnv) (cn : Option («namespace».id modN conN)) :
  LIST_REL (lift_value_rel C E) vs vs' →
  OPTREL (lift_value_rel C E) (build_conv c cn vs) (build_conv c cn vs') := by
  intro h
  have hc : ∀ st, lift_value_rel C E (Conv st vs) (Conv st vs') :=
    fun st => (lift_value_rel_cases_l.2.2.1 _ _ _ _ _).mpr ⟨_,rfl,h⟩
  cases cn with
  | none => exact hc none
  | some i =>
    simp only [build_conv]
    cases nsLookup c i with
    | none => trivial
    | some p => exact hc (some p.2)

/- HOL4: ∀fs trees bound ren st funs st'.
    lift_funs bound ren st fs trees = (funs,st') ⇒
    MAP (λ(f,x,e). (f,x)) funs = TAKE (LENGTH trees) fs -/
theorem lift_funs_bindings_prefix : ∀ fs trees bound ren st funs st',
    lift_funs bound ren st fs trees = (funs,st') →
    MAP (fun (f,x,e) => (f,x)) funs = TAKE (LENGTH trees) fs := by
  intro fs
  induction fs with
  | nil =>
    intro ts b r s ys t h
    cases ts <;> simp [lift_funs] at h <;> simp [← h.1]
  | cons p ps ih =>
    rintro (_|⟨a,ts⟩) b r s ys t h
    · simp [lift_funs] at h
      simp [← h.1]
    · rcases p with ⟨name,x⟩
      rw [lift_funs] at h
      simp only at h
      generalize hz : (if is_Fun (tree_exp a) then _ else _) = z at h
      rcases z with ⟨e,u⟩
      obtain ⟨ws,v,hv⟩ : ∃ ws v, lift_funs b r u ps ts = (ws,v) := ⟨_,_,rfl⟩
      simp only [hv,Prod.mk.injEq] at h
      rw [← h.1]
      exact congrArg (List.cons (name,x)) (ih ts b r u ws v hv)

/- HOL4: lift_funs bound ren st fs trees = (funs,st') ⇒
  MAP FST funs = TAKE (LENGTH trees) (MAP FST fs) -/
theorem lift_funs_names_prefix : lift_funs bound ren st fs trees = (funs,st') →
  MAP Prod.fst funs = TAKE (LENGTH trees) (MAP Prod.fst fs) := by
  intro h
  have he := congrArg (List.map Prod.fst) (lift_funs_bindings_prefix _ _ _ _ _ _ _ h)
  simpa [List.map_map,Function.comp_def,List.map_take] using he

/- HOL4: ∀ps trees mode bound ren st pes st1.
    lift_pes mode bound ren st ps trees = (pes,st1) ∧
    LENGTH ps ≤ LENGTH trees ⇒ MAP FST pes = ps -/
theorem lift_pes_patterns : ∀ ps trees mode bound ren st pes st1,
    lift_pes mode bound ren st ps trees = (pes,st1) ∧
    LENGTH ps ≤ LENGTH trees → MAP Prod.fst pes = ps := by
  intro ps
  induction ps with
  | nil =>
    rintro (_|⟨a,ts⟩) m b r s ys t ⟨h,_⟩ <;> simp [lift_pes] at h <;> simp [← h.1]
  | cons p ps ih =>
    rintro (_|⟨a,ts⟩) m b r s ys t ⟨h,hl⟩
    · simp at hl
    rw [lift_pes] at h
    simp only at h
    generalize hz : lift_exp _ _ _ _ a = z at h
    rcases z with ⟨e,u⟩
    obtain ⟨ws,v,hv⟩ : ∃ ws v, lift_pes m b r u ps ts = (ws,v) := ⟨_,_,rfl⟩
    simp only [hv,Prod.mk.injEq] at h
    rw [← h.1]
    exact congrArg (List.cons p) (ih ts m b r u ws v ⟨hv,Nat.le_of_succ_le_succ hl⟩)

/- HOL4: annotate_pes t pes = (trees,n,fvs) ∧
  lift_pes mode bound ren st (MAP FST pes) trees = (pes',st1) ⇒
  MAP FST pes' = MAP FST pes -/
theorem lift_annotated_pes_patterns : annotate_pes t pes = (trees,n,fvs) ∧
  lift_pes mode bound ren st (MAP Prod.fst pes) trees = (pes',st1) →
  MAP Prod.fst pes' = MAP Prod.fst pes := by
  rintro ⟨ha,hl⟩
  apply lift_pes_patterns _ _ _ _ _ _ _ _ ⟨hl,?_⟩
  rw [annotate_LENGTH.2.1 _ _ _ _ _ ha]
  simp

/- HOL4: (∀f f' arg arg'. C f f' ∧ lift_value_rel C E arg arg' ⇒
    OPTREL P (do_opapp [f,arg]) (do_opapp [f',arg'])) ∧
  LIST_REL (lift_value_rel C E) vs vs' ⇒
  OPTREL P (do_opapp vs) (do_opapp vs') -/
theorem lift_value_rel_opapp (C : VR) (E : EnvV → EnvV → Prop)
    (P : (EnvV × exp) → (EnvV × exp) → Prop)
    (vs vs' : List v) :
  (∀ f f' arg arg', C f f' ∧ lift_value_rel C E arg arg' →
    OPTREL P (do_opapp [f,arg]) (do_opapp [f',arg'])) ∧
  LIST_REL (lift_value_rel C E) vs vs' →
  OPTREL P (do_opapp vs) (do_opapp vs') := by
  rintro ⟨hc,h⟩
  rcases vs with _|⟨f,_|⟨a,_|⟨x,xs⟩⟩⟩ <;>
    rcases vs' with _|⟨g,_|⟨b,_|⟨y,ys⟩⟩⟩ <;>
    simp only [LIST_REL,and_false] at h <;> try contradiction
  all_goals try solve | simp [do_opapp,OPTREL]
  obtain ⟨hl,hp,hv,hw,hf,hr,he⟩ := lift_value_rel_cases_l
  have hfg := h.1
  cases f <;> simp only [hl,hp,hv,hw,hf,hr,he] at hfg
  · subst g; trivial
  · obtain ⟨_,rfl,_⟩ := hfg; trivial
  · obtain ⟨_,_,_,rfl,hf'⟩ := hfg; exact hc _ _ _ _ ⟨hf',h.2.1⟩
  · obtain ⟨_,_,_,rfl,hr'⟩ := hfg; exact hc _ _ _ _ ⟨hr',h.2.1⟩
  · subst g; trivial
  · obtain ⟨_,rfl,_⟩ := hfg; trivial
  · obtain ⟨_,rfl,_⟩ := hfg; trivial

/- HOL4: ∀v v'. lift_value_rel C E v v' ⇒
    OPTREL (LIST_REL (lift_value_rel C E)) (v_to_list v) (v_to_list v') -/
theorem lift_value_rel_v_to_list (C : VR) (E : EnvV → EnvV → Prop) : ∀ (a a' : v), lift_value_rel C E a a' →
  OPTREL (LIST_REL (lift_value_rel C E)) (v_to_list a) (v_to_list a') := by
  intro a b h
  have hs : shape_val_rel (lift_value_rel C E) := by
    obtain ⟨hl,hp,hc,hw,hf,hr,he⟩ := lift_value_rel_cases_l
    refine ⟨hl C E,hp C E,hc C E,hw C E,?_,?_,?_⟩
    · intro s x e y hy
      obtain ⟨_,_,_,rfl,_⟩ := (hf C E _ _ _ _).mp hy
      simp [is_clos]
    · intro s fs x y hy
      obtain ⟨_,_,_,rfl,_⟩ := (hr C E _ _ _ _).mp hy
      simp [is_clos]
    · intro s i y hy
      obtain ⟨t,rfl,_⟩ := (he C E _ _ _).mp hy
      exact ⟨t,rfl⟩
  exact Aux.form_v_to_list (Aux.form_shape hs) h

/- HOL4: ∀n vs env.
    pmatch_list envC st (REPLICATE n Pany) vs env =
    if LENGTH vs = n then Match env else Match_type_error -/
theorem pmatch_list_REPLICATE_Pany : ∀ n vs env,
    pmatch_list envC st (REPLICATE n Pany) vs env =
    if LENGTH vs = n then Match env else Match_type_error := by
  intro n
  induction n with
  | zero => intro vs env; cases vs <;> simp [pmatch_list,REPLICATE,LENGTH]
  | succ n ih =>
    intro vs env
    cases vs <;> simp [pmatch_list,REPLICATE,LENGTH,pmatch,ih]

/- HOL4: (∀c sa x y.
     lift_value_rel C E x y ∧ check_shape c sa x ⇒ check_shape c sa y) ∧
  (∀c sas xs ys.
     LIST_REL (lift_value_rel C E) xs ys ∧ check_shapes c sas xs ⇒
     check_shapes c sas ys) -/
theorem lift_value_rel_check_shape (C : VR) (E : EnvV → EnvV → Prop) :
  (∀ c sa x y, lift_value_rel C E x y ∧ check_shape c sa x → check_shape c sa y) ∧
  (∀ c sas xs ys, LIST_REL (lift_value_rel C E) xs ys ∧ check_shapes c sas xs →
    check_shapes c sas ys) := by
  have main : ∀ c n, (∀ sa, sizeOf sa < n → ∀ x y, lift_value_rel C E x y → check_shape c sa x → check_shape c sa y) ∧
      (∀ sas, sizeOf sas < n → ∀ xs ys, LIST_REL (lift_value_rel C E) xs ys → check_shapes c sas xs → check_shapes c sas ys) := by
    intro c n
    induction n with
    | zero => constructor <;> intros <;> omega
    | succ n ih =>
      constructor
      · intro sa hn x y hr h
        obtain ⟨hl,hp,hv,hw,hf,hrc,he⟩ := lift_value_rel_cases_l
        cases sa with
        | AnyA => simp [check_shape]
        | PrimA ty =>
          simp only [check_shape] at h ⊢
          rcases prim_type_cases ty with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [check_type] at h ⊢
          · rcases h with h|h
            · exact .inl ((lift_value_rel_bool C E _ _ _ hr).mp h)
            · exact .inr ((lift_value_rel_bool C E _ _ _ hr).mp h)
          all_goals
            obtain ⟨w,rfl⟩ := h
            exact ⟨w,(hl _ _ _ _).mp hr⟩
        | ConsA cn =>
          simp only [check_shape] at h ⊢
          intro hh
          apply h
          have hm := lift_value_rel_pmatch.1 c [] [] (Pcon (some cn) (REPLICATE (con_arity c cn) Pany)) x y [] [] C E
            ⟨hr,trivial,fun loc => by simp [store_lookup,OPTREL]⟩
          rw [hh] at hm
          generalize pmatch c [] (Pcon (some cn) (REPLICATE (con_arity c cn) Pany)) x [] = z at hm ⊢
          cases z <;> simp only [lift_match_rel] at hm ⊢
        | TupleA sas =>
          simp only [check_shape] at h ⊢
          cases x with
          | Conv st xs =>
            obtain ⟨ys,rfl,hs⟩ := (hv _ _ _ _ _).mp hr
            cases st with
            | none => exact ih.2 _ (by simp at hn; omega) _ _ hs h
            | some => exact h
          | _ => exact h.elim
        | ListA sa =>
          simp only [check_shape] at h ⊢
          have ho := lift_value_rel_v_to_list C E _ _ hr
          generalize v_to_list x = a at *
          generalize v_to_list y = b at *
          cases a <;> cases b <;> simp only [OPTREL] at ho
          · exact h
          · rename_i xs ys
            simp only at h ⊢
            clear hr
            induction xs generalizing ys with
            | nil => cases ys with
              | nil => trivial
              | cons => cases ho
            | cons a xs hi =>
              cases ys with
              | nil => cases ho
              | cons b ys => exact ⟨ih.1 _ (by simp at hn; omega) _ _ ho.1 h.1,hi h.2 _ ho.2⟩
      · intro sas hn xs ys hr h
        cases sas <;> cases xs <;> cases ys <;> simp only [LIST_REL,check_shapes] at hr h ⊢
        simp at hn
        exact ⟨ih.1 _ (by omega) _ _ hr.1 h.1,ih.2 _ (by omega) _ _ hr.2 h.2⟩
  exact ⟨fun c sa x y h => (main c _).1 sa (Nat.lt_succ_self _) x y h.1 h.2,
    fun c sa x y h => (main c _).2 sa (Nat.lt_succ_self _) x y h.1 h.2⟩

/- HOL4: LIST_REL (sv_rel (lift_value_rel C E)) refs refs' ∧
  LIST_REL (lift_value_rel C E) vs vs' ⇒
  lift_thunk_result_rel (lift_value_rel C E)
    (dest_thunk vs refs) (dest_thunk vs' refs') -/
theorem lift_value_rel_dest_thunk (C : VR) (E : EnvV → EnvV → Prop)
    (refs refs' : List (store_v v)) (vs vs' : List v) :
  LIST_REL (sv_rel (lift_value_rel C E)) refs refs' ∧
  LIST_REL (lift_value_rel C E) vs vs' →
  lift_thunk_result_rel (lift_value_rel C E) (dest_thunk vs refs) (dest_thunk vs' refs') := by
  rintro ⟨hs,h⟩
  rcases vs with _|⟨x,_|⟨z,zs⟩⟩ <;>
    rcases vs' with _|⟨y,_|⟨w,ws⟩⟩ <;>
    simp only [LIST_REL,and_false] at h <;> try contradiction
  all_goals try solve | simp [dest_thunk,lift_thunk_result_rel]
  obtain ⟨hl,hp,hv,hw,hf,hr,he⟩ := lift_value_rel_cases_l
  have hxy := h.1
  cases x <;> simp only [hl,hp,hv,hw,hf,hr,he] at hxy
  · subst y; simp [dest_thunk,lift_thunk_result_rel]
  · obtain ⟨_,rfl,_⟩ := hxy; simp [dest_thunk,lift_thunk_result_rel]
  · obtain ⟨_,_,_,rfl,_⟩ := hxy; simp [dest_thunk,lift_thunk_result_rel]
  · obtain ⟨_,_,_,rfl,_⟩ := hxy; simp [dest_thunk,lift_thunk_result_rel]
  · rename_i b n
    subst y
    have hh := LIST_REL_OPTREL_store_lookup _ _ _ n hs
    rw [dest_thunk,dest_thunk]
    generalize store_lookup n refs = r at *
    generalize store_lookup n refs' = t at *
    rcases r with _|⟨_|_|_|⟨m,a⟩⟩ <;> rcases t with _|⟨_|_|_|⟨k,d⟩⟩ <;>
      simp only [OPTREL,sv_rel] at hh <;> try contradiction
    all_goals try solve | trivial
    obtain ⟨rfl,hd⟩ := hh
    cases m <;> by_cases h : b <;> simp [h,lift_thunk_result_rel,hd]
  · obtain ⟨_,rfl,_⟩ := hxy; simp [dest_thunk,lift_thunk_result_rel]
  · obtain ⟨_,rfl,_⟩ := hxy; simp [dest_thunk,lift_thunk_result_rel]

/- HOL4: LIST_REL (sv_rel (lift_value_rel C E)) refs refs' ∧
  lift_value_rel C E value value' ⇒
  OPTREL (LIST_REL (sv_rel (lift_value_rel C E)))
    (update_thunk [Loc F location] refs [value])
    (update_thunk [Loc F location] refs' [value']) -/
theorem lift_value_rel_update_thunk_call (C : VR) (E : EnvV → EnvV → Prop)
    (refs refs' : List (store_v v)) (value value' : v) (location : Nat) :
  LIST_REL (sv_rel (lift_value_rel C E)) refs refs' ∧ lift_value_rel C E value value' →
  OPTREL (LIST_REL (sv_rel (lift_value_rel C E)))
    (update_thunk [Loc False location] refs [value])
    (update_thunk [Loc False location] refs' [value']) := by
  rintro ⟨hs,hv⟩
  have hd := lift_value_rel_dest_thunk C E refs refs' [value] [value'] ⟨hs,hv,trivial⟩
  simp only [update_thunk,if_false]
  generalize dest_thunk [value] refs = x at *
  generalize dest_thunk [value'] refs' = y at *
  cases x <;> cases y <;> simp only [lift_thunk_result_rel] at hd <;> try contradiction
  all_goals try solve | trivial
  exact store_assign_OPTREL_sv_rel _ _ _ _ _ _ ⟨hs,rfl,hv⟩

/- HOL4: ∀vs refs values vs' refs' values'.
    LIST_REL (sv_rel (lift_value_rel C E)) refs refs' ∧
    LIST_REL (lift_value_rel C E) vs vs' ∧
    LIST_REL (lift_value_rel C E) values values' ⇒
    OPTREL (LIST_REL (sv_rel (lift_value_rel C E)))
      (update_thunk vs refs values) (update_thunk vs' refs' values') -/
theorem lift_value_rel_update_thunk (C : VR) (E : EnvV → EnvV → Prop) : ∀ (vs refs values vs' refs' values'),
  LIST_REL (sv_rel (lift_value_rel C E)) refs refs' ∧
  LIST_REL (lift_value_rel C E) vs vs' ∧ LIST_REL (lift_value_rel C E) values values' →
  OPTREL (LIST_REL (sv_rel (lift_value_rel C E)))
    (update_thunk vs refs values) (update_thunk vs' refs' values') := by
  rintro vs refs values vs' refs' values' ⟨hs,h,hv⟩
  rcases vs with _|⟨x,_|⟨z,zs⟩⟩ <;>
    rcases vs' with _|⟨y,_|⟨w,ws⟩⟩ <;>
    simp only [LIST_REL,and_false] at h <;> try contradiction
  all_goals try solve | simp [update_thunk,OPTREL]
  obtain ⟨hl,hp,hh,hw,hf,hr,he⟩ := lift_value_rel_cases_l
  have hxy := h.1
  cases x <;> simp only [hl,hp,hh,hw,hf,hr,he] at hxy
  · subst y; simp [update_thunk,OPTREL]
  · obtain ⟨_,rfl,_⟩ := hxy; simp [update_thunk,OPTREL]
  · obtain ⟨_,_,_,rfl,_⟩ := hxy; simp [update_thunk,OPTREL]
  · obtain ⟨_,_,_,rfl,_⟩ := hxy; simp [update_thunk,OPTREL]
  · rename_i b n
    subst y
    rcases values with _|⟨a,_|⟨u,us⟩⟩ <;>
      rcases values' with _|⟨d,_|⟨v,vs⟩⟩ <;>
      simp only [LIST_REL,and_false] at hv <;> try contradiction
    all_goals try solve | simp [update_thunk,OPTREL]
    by_cases hb : b
    · simp [update_thunk,hb,OPTREL]
    · rw [show b = False from propext (iff_false_intro hb)]
      exact lift_value_rel_update_thunk_call C E _ _ _ _ _ ⟨hs,hv.1⟩
  · obtain ⟨_,rfl,_⟩ := hxy; simp [update_thunk,OPTREL]
  · obtain ⟨_,rfl,_⟩ := hxy; simp [update_thunk,OPTREL]

/- HOL4: shape_val_rel (lift_value_rel C E) -/
theorem lift_value_rel_shape (C : VR) (E : EnvV → EnvV → Prop) : shape_val_rel (lift_value_rel C E) := by
  obtain ⟨hl,hp,hc,hw,hf,hr,he⟩ := lift_value_rel_cases_l
  refine ⟨hl C E,hp C E,hc C E,hw C E,?_,?_,?_⟩
  · intro s x e y h
    obtain ⟨_,_,_,rfl,_⟩ := (hf C E _ _ _ _).mp h
    simp [is_clos]
  · intro s fs x y h
    obtain ⟨_,_,_,rfl,_⟩ := (hr C E _ _ _ _).mp h
    simp [is_clos]
  · intro s i y h
    obtain ⟨t,rfl,_⟩ := (he C E _ _ _).mp h
    exact ⟨t,rfl⟩

/- HOL4: (∀v v'. lift_value_rel C E v v' ⇒
    concrete_v v = concrete_v v' ∧ (concrete_v v ⇒ v = v')) ∧
  (∀vs vs'. LIST_REL (lift_value_rel C E) vs vs' ⇒
    concrete_v_list vs = concrete_v_list vs' ∧
    (concrete_v_list vs ⇒ vs = vs')) -/
theorem lift_value_rel_concrete (C : VR) (E : EnvV → EnvV → Prop) :
  (∀ v v', lift_value_rel C E v v' → concrete_v v = concrete_v v' ∧
    (concrete_v v → v = v')) ∧
  (∀ vs vs', LIST_REL (lift_value_rel C E) vs vs' →
    concrete_v_list vs = concrete_v_list vs' ∧ (concrete_v_list vs → vs = vs')) := by
  let Q : VR := fun x y => concrete_v x = concrete_v y ∧ (concrete_v x → x = y)
  have hs : ∀ xs ys, LIST_REL Q xs ys →
      concrete_v_list xs = concrete_v_list ys ∧ (concrete_v_list xs → xs = ys) := by
    intro xs
    induction xs with
    | nil => intro ys h; cases ys <;> simp_all [LIST_REL]
    | cons x xs ih =>
      rintro (_|⟨y,ys⟩) h
      · cases h
      obtain ⟨he,hf⟩ := ih ys h.2
      simp only [concrete_v_list]
      exact ⟨by rw [h.1.1,he],fun ha => by rw [h.1.2 ha.1,hf ha.2]⟩
  have hv : ∀ x y, lift_value_rel C E x y → Q x y := by
    intro x y h
    apply h Q
    · intro; exact ⟨rfl,fun _ => rfl⟩
    · intros; exact ⟨rfl,fun _ => rfl⟩
    · intro c xs ys hr
      exact ⟨(hs _ _ hr).1,fun hx => congrArg (Conv c) ((hs _ _ hr).2 hx)⟩
    · intro xs ys hr
      exact ⟨(hs _ _ hr).1,fun hx => congrArg Vectorv ((hs _ _ hr).2 hx)⟩
    all_goals intros; exact ⟨rfl,fun hx => False.elim hx⟩
  refine ⟨hv,?_⟩
  intro xs ys hr
  apply hs
  induction xs generalizing ys with
  | nil => cases ys <;> exact hr
  | cons x xs ih =>
    cases ys with
    | nil => cases hr
    | cons y ys => exact ⟨hv _ _ hr.1,ih _ hr.2⟩

/- HOL4: lift_value_rel C E v v' ⇒
  v_to_mlstring v = v_to_mlstring v' ∧ v_to_word64 v = v_to_word64 v' -/
theorem lift_value_rel_compiler_literals (C : VR) (E : EnvV → EnvV → Prop) (a a' : v) : lift_value_rel C E a a' →
  v_to_mlstring a = v_to_mlstring a' ∧ v_to_word64 a = v_to_word64 a' := by
  intro h
  apply h (fun a b => v_to_mlstring a = v_to_mlstring b ∧ v_to_word64 a = v_to_word64 b)
  all_goals intros; exact ⟨rfl,rfl⟩

/- HOL4: lift_value_rel C E v v' ⇒ v_to_word64_list v = v_to_word64_list v' -/
theorem lift_value_rel_compiler_words (C : VR) (E : EnvV → EnvV → Prop) (a a' : v) : lift_value_rel C E a a' →
  v_to_word64_list a = v_to_word64_list a' := by
  intro h
  have hl := lift_value_rel_v_to_list C E _ _ h
  unfold v_to_word64_list
  cases hx : v_to_list a <;> cases hy : v_to_list a' <;>
    simp only [hx,hy,OPTREL] at hl <;> try contradiction
  · rfl
  rename_i xs ys
  suffices MAP v_to_word64 xs = MAP v_to_word64 ys from congrArg maybe_all_list this
  clear hx hy
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [LIST_REL]
  | cons x xs ih =>
    cases ys with
    | nil => cases hl
    | cons y ys =>
      simp only [MAP,List.map_cons]
      rw [(lift_value_rel_compiler_literals C E _ _ hl.1).2]
      exact congrArg (List.cons _) (ih _ hl.2)

/- HOL4: lift_value_rel C E previous previous' ∧
  lift_value_rel C E compiler_value compiler_value' ∧
  lift_value_rel C E bytes bytes' ∧ lift_value_rel C E words words' ⇒
  compiler_agrees compiler (id,previous,decs) (compiler_value,bytes,words) =
  compiler_agrees compiler (id,previous',decs) (compiler_value',bytes',words') -/
theorem lift_value_rel_compiler_agrees (C : VR) (E : EnvV → EnvV → Prop)
    (compiler : compiler_fun) (id : Nat × Nat)
    (decs : List dec) (previous previous' compiler_value compiler_value' bytes bytes' words words' : v) :
  lift_value_rel C E previous previous' ∧ lift_value_rel C E compiler_value compiler_value' ∧
  lift_value_rel C E bytes bytes' ∧ lift_value_rel C E words words' →
  compiler_agrees compiler (id,previous,decs) (compiler_value,bytes,words) =
  compiler_agrees compiler (id,previous',decs) (compiler_value',bytes',words') := by
  rintro ⟨hp,hv,hb,hw⟩
  obtain ⟨ep,fp⟩ := (lift_value_rel_concrete C E).1 _ _ hp
  obtain ⟨ev,fv⟩ := (lift_value_rel_concrete C E).1 _ _ hv
  have eb := (lift_value_rel_compiler_literals C E _ _ hb).1
  have ew := lift_value_rel_compiler_words C E _ _ hw
  by_cases p : concrete_v previous
  · by_cases q : concrete_v compiler_value
    · rw [fp p,fv q]
      simp only [compiler_agrees,eb,ew]
    · have q' := ev ▸ q
      simp only [compiler_agrees,eb,ew]
      split <;> split <;> simp_all
  · have p' := ep ▸ p
    simp only [compiler_agrees,eb,ew]
    split <;> split <;> simp_all

/- HOL4: do_eval vs (SOME (EvalDecs s)) = SOME r ⇒
  ∃env id previous program compiler_value bytes words.
    vs = [Env env id; previous; program; compiler_value; bytes; words] -/
theorem do_eval_decs_shape (vs : List v) (s : eval_decs_state) (r : sem_env v × List dec × Option eval_state) :
  do_eval vs (some (EvalDecs s)) = some r →
  ∃ env id previous program compiler_value bytes words,
    vs = [Env env id, previous, program, compiler_value, bytes, words] := by
  intro h
  unfold evalSem.do_eval at h
  split at h
  · exact ⟨_,_,_,_,_,_,_,rfl⟩
  · rename_i he; cases he
  · cases h

/- HOL4: E env env' ∧
  lift_value_rel C E previous previous' ∧ lift_value_rel C E program program' ∧
  lift_value_rel C E compiler_value compiler_value' ∧
  lift_value_rel C E bytes bytes' ∧ lift_value_rel C E words words' ⇒
  OPTREL (λ(env,decs,es) (env',decs',es').
    E env env' ∧ decs = decs' ∧ es = es')
    (do_eval [Env env id; previous; program; compiler_value; bytes; words]
      (SOME (EvalDecs eval_decs)))
    (do_eval [Env env' id; previous'; program'; compiler_value'; bytes'; words']
      (SOME (EvalDecs eval_decs))) -/
theorem lift_value_rel_do_eval_decs_call (C : VR) (E : EnvV → EnvV → Prop)
    (env env' : EnvV) (id : Nat × Nat) (previous previous' program program' compiler_value compiler_value' bytes bytes' words words' : v)
    (eval_decs : eval_decs_state) :
  E env env' ∧ lift_value_rel C E previous previous' ∧ lift_value_rel C E program program' ∧
  lift_value_rel C E compiler_value compiler_value' ∧ lift_value_rel C E bytes bytes' ∧ lift_value_rel C E words words' →
  OPTREL (fun (x y : EnvV × List dec × Option eval_state) => E x.1 y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2 = y.2.2)
    (do_eval [Env env id, previous, program, compiler_value, bytes, words] (some (EvalDecs eval_decs)))
    (do_eval [Env env' id, previous', program', compiler_value', bytes', words'] (some (EvalDecs eval_decs))) := by
  rintro ⟨hen,hp,hd,hv,hb,hw⟩
  obtain ⟨ed,fd⟩ := (lift_value_rel_concrete C E).1 _ _ hd
  obtain ⟨ep,fp⟩ := (lift_value_rel_concrete C E).1 _ _ hp
  obtain ⟨ev,fv⟩ := (lift_value_rel_concrete C E).1 _ _ hv
  by_cases d : concrete_v program
  · rw [fd d]
    simp only [evalSem.do_eval]
    cases eval_decs.decode_decs program' with
    | none => trivial
    | some ds =>
      have he := lift_value_rel_compiler_agrees C E eval_decs.compiler id ds
        _ _ _ _ _ _ _ _ ⟨hp,hv,hb,hw⟩
      have valid : compiler_agrees eval_decs.compiler (id,previous,ds) (compiler_value,bytes,words) →
          previous = previous' ∧ compiler_value = compiler_value' := by
        unfold compiler_agrees
        split
        · intro h; exact ⟨fp h.2.2.2.2,fv h.2.2.2.1⟩
        · exact False.elim
      simp only [← he]
      split
      · rename_i h
        obtain ⟨rfl,rfl⟩ := valid h.2.2
        rw [if_pos h]
        exact ⟨hen,rfl,rfl⟩
      · rename_i h
        rw [if_neg (by
          intro hc
          obtain ⟨rfl,rfl⟩ := valid hc.2.2
          exact h hc)]
        trivial
  · have d' : ¬ concrete_v program' := ed ▸ d
    simp only [evalSem.do_eval]
    cases eval_decs.decode_decs program <;> cases eval_decs.decode_decs program' <;>
      simp [d,d',OPTREL]

/- HOL4: LIST_REL (lift_value_rel C E) vs vs' ⇒
  OPTREL (λ(env,decs,es) (env',decs',es').
    E env env' ∧ decs = decs' ∧ es = es')
    (do_eval vs (SOME (EvalDecs eval_decs)))
    (do_eval vs' (SOME (EvalDecs eval_decs))) -/
theorem lift_value_rel_do_eval_decs (C : VR) (E : EnvV → EnvV → Prop)
    (eval_decs : eval_decs_state) (vs vs' : List v) :
  LIST_REL (lift_value_rel C E) vs vs' →
  OPTREL (fun (x y : EnvV × List dec × Option eval_state) => E x.1 y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2 = y.2.2)
    (do_eval vs (some (EvalDecs eval_decs))) (do_eval vs' (some (EvalDecs eval_decs))) := by
  intro h
  rcases vs with _|⟨x,_|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨f,fs⟩⟩⟩⟩⟩⟩⟩ <;>
    rcases vs' with _|⟨y,_|⟨a',_|⟨b',_|⟨c',_|⟨d',_|⟨e',_|⟨g,gs⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [LIST_REL,and_false] at h <;> try contradiction
  all_goals try solve | simp [evalSem.do_eval,OPTREL]
  obtain ⟨hl,hp,hv,hw,hf,hr,he⟩ := lift_value_rel_cases_l
  have hxy := h.1
  cases x <;> simp only [hl,hp,hv,hw,hf,hr,he] at hxy
  · subst y; trivial
  · obtain ⟨_,rfl,_⟩ := hxy; trivial
  · obtain ⟨_,_,_,rfl,_⟩ := hxy; trivial
  · obtain ⟨_,_,_,rfl,_⟩ := hxy; trivial
  · subst y; trivial
  · obtain ⟨_,rfl,_⟩ := hxy; trivial
  · obtain ⟨_,rfl,hE⟩ := hxy
    exact lift_value_rel_do_eval_decs_call C E _ _ _ _ _ _ _ _ _ _ _ _ _ _
      ⟨hE,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1⟩

/- HOL4: lift_state_rel R D (s:'ffi evalSem$state) s' ∧
  (∀r. s.eval_state ≠ SOME (EvalRun r)) ∧
  [HOL4 proof text removed]
  [HOL4 proof text removed]
  (∀r. s'.eval_state ≠ SOME (EvalPending r)) ∧
  OPTREL (λ(env,decs,es) (env',decs',es').
    E env env' ∧ P decs decs' ∧ D es es')
    (do_eval vs s.eval_state) (do_eval vs' s'.eval_state) ⇒
  lift_eval_result_rel R D
    (λ(env,decs) (env',decs'). E env env' ∧ P decs decs')
    (do_eval_res vs s) (do_eval_res vs' s') -/
theorem lift_do_eval_res (R : VR) (D : DR) (E : EnvV → EnvV → Prop)
    (P : List dec → List dec → Prop) (s s' : evalSem.state φ) (vs vs' : List v) :
  lift_state_rel R D s s' ∧
  (∀ r, s.eval_state ≠ some (EvalRun r)) ∧ (∀ r, s'.eval_state ≠ some (EvalRun r)) ∧
  (∀ r, s.eval_state ≠ some (EvalPending r)) ∧ (∀ r, s'.eval_state ≠ some (EvalPending r)) ∧
  OPTREL (fun x y => E x.1 y.1 ∧ P x.2.1 y.2.1 ∧ D x.2.2 y.2.2)
    (do_eval vs s.eval_state) (do_eval vs' s'.eval_state) →
  lift_eval_result_rel R D (fun x y => E x.1 y.1 ∧ P x.2 y.2)
    (do_eval_res vs s) (do_eval_res vs' s') := by
  rintro ⟨hs,hr,ht,_,_,h⟩
  unfold do_eval_res
  dsimp only
  generalize evalSem.do_eval vs s.eval_state = a at *
  generalize evalSem.do_eval vs' s'.eval_state = b at *
  rcases a with _|⟨x,xs,u⟩ <;> rcases b with _|⟨y,ys,w⟩ <;> simp only [OPTREL] at h <;> try contradiction
  · dsimp only
    cases h1 : s.eval_state with
    | none =>
      cases h2 : s'.eval_state with
      | none => exact ⟨hs,rfl⟩
      | some z => cases z <;> first | exact ⟨hs,rfl⟩ | exact (ht _ h2).elim
    | some z =>
      cases z <;> try exact (hr _ h1).elim
      all_goals
        cases h2 : s'.eval_state with
        | none => exact ⟨hs,rfl⟩
        | some w => cases w <;> first | exact ⟨hs,rfl⟩ | exact (ht _ h2).elim
  · obtain ⟨hc,hf,ho,hn,he,_,hl⟩ := hs
    exact ⟨⟨hc,hf,by simp [ho],hn,he,h.2.2,hl⟩,h.1,h.2.1⟩

/- HOL4: ∀env e v. lift_pure_value env e v ⇒
  ∀s:'ffi evalSem$state. evaluate s env [e] = (s,Rval [v]) -/
theorem lift_pure_value_evaluates : ∀ (env : EnvV) (e : exp) (value : v), lift_pure_value env e value →
  ∀ (s : evalSem.state φ), evaluate s env [e] = (s,Rval [value]) := by
  intro env e a h
  apply h (fun e a => ∀ s : evalSem.state φ, evaluate s env [e] = (s,Rval [a]))
  · intro l s; rw [evaluate]
  · intro x b s; rw [evaluate]
  · intro i u hi s; rw [evaluate,hi]
  · rintro c es vs u ⟨hr,hc,hb⟩ s
    let P := fun e a => ∀ s : evalSem.state φ, evaluate s env [e] = (s,Rval [a])
    have rev : ∀ xs ys, LIST_REL P xs ys → LIST_REL P xs.reverse ys.reverse := by
      intro xs
      induction xs with
      | nil => intro ys hy; cases ys; trivial; cases hy
      | cons x xs ih =>
        rintro (_|⟨y,ys⟩) hy
        · cases hy
        rw [List.reverse_cons,List.reverse_cons]
        exact Aux.LIST_REL_append _ _ _ _ _ (ih _ hy.2) ⟨hy.1,trivial⟩
    have ev : ∀ xs ys, LIST_REL P xs ys → evaluate s env xs = (s,Rval ys) := by
      intro xs
      induction xs with
      | nil => rintro (_|⟨y,ys⟩) hy; rw [evaluate]; cases hy
      | cons x xs ih =>
        rintro (_|⟨y,ys⟩) hy
        · cases hy
        have hx := hy.1 s
        have ht := ih ys hy.2
        cases xs with
        | nil => cases ys <;> simp_all only [LIST_REL,and_false]
        | cons z zs =>
          have hf : evalSem.fix_clock s (evaluate s env [x]) = (s,Rval [y]) := by
            simp [hx,evalSem.fix_clock]
          rw [evaluate,hf]
          simp [ht,HD]
    rw [evaluate,if_pos hc,ev _ _ (rev _ _ hr)]
    simp [REVERSE,hb]
  · intro x a t ih s; rw [evaluate]; exact ih s
  · intro x a l ih s; rw [evaluate]; exact ih s

/- HOL4: ∀ds env target. lift_global_decs ds env target ⇒
  ∀s:'ffi evalSem$state. lift_decs_env s ds env target -/
theorem lift_global_decs_evaluates : ∀ ds env target, lift_global_decs ds env target →
  ∀ (s : evalSem.state φ), lift_decs_env s ds env target := by
  intro ds env target h s
  induction h with
  | nil => rw [lift_decs_env]
  | @valDecl env n e a ds t hv hc _ ih =>
    rw [lift_decs_env]
    refine ⟨_,evaluate_value_binding s env e a n ⟨lift_pure_value_evaluates _ _ _ hv s,hc⟩,?_⟩
    rw [extend_dec_env_sing]
    exact ih
  | @recDecl env fs ds t hd hc _ ih =>
    rw [lift_decs_env]
    refine ⟨{v := build_rec_env fs env nsEmpty, c := nsEmpty},?_,?_⟩
    · rw [evaluate_decs,if_pos ⟨hd,hc⟩]
    · rw [extend_dec_env_build_rec_env]
      exact ih

/- HOL4: ∀xs env middle. lift_global_decs xs env middle ⇒
  ∀ys target. lift_global_decs ys middle target ⇒
    lift_global_decs (xs ++ ys) env target -/
theorem lift_global_decs_append : ∀ xs env middle, lift_global_decs xs env middle →
  ∀ ys target, lift_global_decs ys middle target →
    lift_global_decs (xs ++ ys) env target := by
  intro xs env middle h
  induction h with
  | nil => intro ys target hy; exact hy
  | valDecl hp hc ht ih =>
      intro ys target hy
      exact lift_global_decs.valDecl hp hc (ih ys target hy)
  | recDecl hd hc ht ih =>
      intro ys target hy
      exact lift_global_decs.recDecl hd hc (ih ys target hy)

/- HOL4: lift_global_decs (REVERSE ds) base target ∧
  lift_pure_value target e v ∧ check_exp_constructors target.c e ∧
  emit_value e (n,ds,used) = (result,n1,ds1,used1) ⇒
  lift_global_decs (REVERSE ds1) base
    (target with v := nsBind (make_name n) v target.v) -/
theorem emit_value_global_decs (ds ds1 : List dec) (base target : EnvV) (e : exp) (value : v) (result : exp)
    (n n1 : Nat) (used used1 : Names) :
  lift_global_decs (REVERSE ds) base target ∧
  lift_pure_value target e value ∧ check_exp_constructors target.c e ∧
  emit_value e (n,ds,used) = Prod.mk result (n1,ds1,used1) →
  lift_global_decs (REVERSE ds1) base
    {target with v := nsBind (make_name n) value target.v} := by
  have app : ∀ {xs ys s t u}, lift_global_decs xs s t → lift_global_decs ys t u →
      lift_global_decs (xs ++ ys) s u := by
    intro xs ys s t u h
    induction h with
    | nil => exact fun h => h
    | valDecl hv hc _ ih => exact fun h => .valDecl hv hc (ih h)
    | recDecl hd hc _ ih => exact fun h => .recDecl hd hc (ih h)
  rintro ⟨h,hv,hc,he⟩
  simp only [emit_value,Prod.mk.injEq] at he
  rw [← he.2.2.1]
  simp only [REVERSE,List.reverse_cons]
  exact app h (.valDecl hv hc .nil)

/- HOL4: lift_global_decs (REVERSE ds) base target ∧
  ALL_DISTINCT (MAP FST funs) ∧
  EVERY (λ(f,x,e). check_exp_constructors target.c e) funs ∧
  emit_dec (Dletrec NoLocs funs) (n,ds,used) = (n1,ds1,used1) ⇒
  lift_global_decs (REVERSE ds1) base
    (target with v := build_rec_env funs target target.v) -/
theorem emit_rec_global_decs : lift_global_decs (REVERSE ds) base target ∧
  ALL_DISTINCT (funs.map Prod.fst) ∧
  EVERY (fun z => check_exp_constructors target.c z.2.2) funs ∧
  emit_dec (Dletrec NoLocs funs) (n,ds,used) = (n1,ds1,used1) →
  lift_global_decs (REVERSE ds1) base
    {target with v := build_rec_env funs target target.v} := by
  have app : ∀ {xs ys s t u}, lift_global_decs xs s t → lift_global_decs ys t u →
      lift_global_decs (xs ++ ys) s u := by
    intro xs ys s t u h
    induction h with
    | nil => exact fun h => h
    | valDecl hv hc _ ih => exact fun h => .valDecl hv hc (ih h)
    | recDecl hd hc _ ih => exact fun h => .recDecl hd hc (ih h)
  rintro ⟨h,hv,hc,he⟩
  cases he
  simp only [REVERSE,List.reverse_cons]
  exact app h (.recDecl hv hc .nil)

/- HOL4: lift_global_decs (REVERSE ds) base target ∧
  lift_pure_value target e v ∧ check_exp_constructors target.c e ∧
  emit_dec (Dlet NoLocs (Pvar x) e) (n,ds,used) = (n1,ds1,used1) ⇒
  lift_global_decs (REVERSE ds1) base (target with v := nsBind x v target.v) -/
theorem emit_let_global_decs : lift_global_decs (REVERSE ds) base target ∧
  lift_pure_value target e value ∧ check_exp_constructors target.c e ∧
  emit_dec (Dlet NoLocs (Pvar x) e) (n,ds,used) = (n1,ds1,used1) →
  lift_global_decs (REVERSE ds1) base {target with v := nsBind x value target.v} := by
  have app : ∀ {xs ys s t u}, lift_global_decs xs s t → lift_global_decs ys t u →
      lift_global_decs (xs ++ ys) s u := by
    intro xs ys s t u h
    induction h with
    | nil => exact fun h => h
    | valDecl hv hc _ ih => exact fun h => .valDecl hv hc (ih h)
    | recDecl hd hc _ ih => exact fun h => .recDecl hd hc (ih h)
  rintro ⟨h,hv,hc,he⟩
  cases he
  simp only [REVERSE,List.reverse_cons]
  exact app h (.valDecl hv hc .nil)

/- HOL4: ∀es. EVERY (λe. ∃v. lift_pure_value env e v) es ⇒
    ∃vs. LIST_REL (lift_pure_value env) es vs -/
theorem lift_pure_value_list_exists : ∀ es, EVERY (fun e => ∃ v, lift_pure_value env e v) es →
    ∃ vs, LIST_REL (lift_pure_value env) es vs := by
  intro es
  induction es with
  | nil => exact fun _ => ⟨[],True.intro⟩
  | cons e es ih =>
    intro h
    obtain ⟨x,hx⟩ := h.1
    obtain ⟨xs,hs⟩ := ih h.2
    exact ⟨x::xs,hx,hs⟩

/- HOL4: (lift_pure_value env (Lit lit) v ⇔ v = Litv lit) ∧
  (lift_pure_value env (Fun x e) v ⇔ v = Closure env x e) ∧
  (lift_pure_value env (Var id) v ⇔ nsLookup env.v id = SOME v) ∧
  (lift_pure_value env (Con cn es) v ⇔
    ∃vs. LIST_REL (lift_pure_value env) es vs ∧
      do_con_check env.c cn (LENGTH es) ∧ build_conv env.c cn vs = SOME v) ∧
  (lift_pure_value env (Tannot e ty) v ⇔ lift_pure_value env e v) ∧
  (lift_pure_value env (Lannot e loc) v ⇔ lift_pure_value env e v) -/
theorem lift_pure_value_cases_l :
  (∀ (env : EnvV) (lit : ast.lit) (value : v), lift_pure_value env (Lit lit) value ↔ value = Litv lit) ∧
  (∀ (env : EnvV) (x : varN) (e : exp) (value : v), lift_pure_value env (Fun x e) value ↔ value = Closure env x e) ∧
  (∀ (env : EnvV) (id : IdN) (value : v), lift_pure_value env (Ident id) value ↔ nsLookup env.v id = some value) ∧
  (∀ (env : EnvV) (cn : Option («namespace».id modN conN)) (es : List exp) (value : v),
    lift_pure_value env (Con cn es) value ↔
      ∃ vs, LIST_REL (lift_pure_value env) es vs ∧ do_con_check env.c cn (LENGTH es) ∧
        build_conv env.c cn vs = some value) ∧
  (∀ (env : EnvV) (e : exp) (ty : ast_t) (value : v), lift_pure_value env (Tannot e ty) value ↔ lift_pure_value env e value) ∧
  (∀ (env : EnvV) (e : exp) (loc : locs) (value : v), lift_pure_value env (Lannot e loc) value ↔ lift_pure_value env e value) := by
  have mapR : ∀ (P Q : exp → v → Prop), (∀ e x, P e x → Q e x) →
      ∀ es xs, LIST_REL P es xs → LIST_REL Q es xs := by
    intro P Q h es
    induction es with
    | nil => intro xs hs; cases xs <;> exact hs
    | cons e es ih =>
      rintro (_|⟨x,xs⟩) hs
      · cases hs
      · exact ⟨h _ _ hs.1,ih _ hs.2⟩
  let Q (s : EnvV) (e : exp) (x : v) := match e with
    | Lit l => x = Litv l
    | Fun a b => x = Closure s a b
    | Ident i => nsLookup s.v i = some x
    | Con c es => ∃ xs, LIST_REL (lift_pure_value s) es xs ∧
        do_con_check s.c c (LENGTH es) ∧ build_conv s.c c xs = some x
    | Tannot b _ | Lannot b _ => lift_pure_value s b x
    | _ => False
  have back : ∀ s e x, Q s e x → lift_pure_value s e x := by
    intro s e x h P l f i c t a
    cases e <;> simp only [Q] at h <;> try contradiction
    case Lit => subst x; exact l _
    case Fun => subst x; exact f _ _
    case Ident => exact i _ _ h
    case Con =>
      obtain ⟨xs,hs,hc⟩ := h
      exact c _ _ _ _ ⟨mapR _ _ (fun _ _ hh => hh P l f i c t a) _ _ hs,hc⟩
    case Tannot => exact t _ _ _ (h P l f i c t a)
    case Lannot => exact a _ _ _ (h P l f i c t a)
  have inv : ∀ s e x, lift_pure_value s e x ↔ Q s e x := by
    intro s e x
    refine ⟨fun h => ?_,back _ _ _⟩
    exact h (Q s) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ h => h)
      (fun _ _ xs _ h => ⟨xs,mapR _ _ (back s) _ _ h.1,h.2⟩)
      (fun _ _ _ h => back _ _ _ h) (fun _ _ _ h => back _ _ _ h)
  exact ⟨fun s l x => inv s (Lit l) x,fun s n b x => inv s (Fun n b) x,
    fun s i x => inv s (Ident i) x,fun s c es x => inv s (Con c es) x,
    fun s b t x => inv s (Tannot b t) x,fun s b l x => inv s (Lannot b l) x⟩

/- HOL4: ∀env e. value_ready env e ⇒ ∃v. lift_pure_value env e v -/
theorem value_ready_pure : ∀ env e, value_ready env e → ∃ v, lift_pure_value env e v := by
  intro env e h
  apply h (fun e => ∃ x, lift_pure_value env e x)
  · intro l
    exact ⟨Litv l,fun _ hl _ _ _ _ _ => hl _⟩
  · intro x b
    exact ⟨Closure env x b,fun _ _ hf _ _ _ _ => hf _ _⟩
  · intro i x hx
    exact ⟨x,fun _ _ _ hi _ _ _ => hi _ _ hx⟩
  · rintro c es ⟨hc,hs⟩
    obtain ⟨xs,hx⟩ := lift_pure_value_list_exists _ hs
    have build : ∃ x, build_conv env.c c xs = some x := by
      cases c with
      | none => exact ⟨_,rfl⟩
      | some i =>
        simp only [do_con_check,build_conv] at hc ⊢
        cases he : nsLookup env.c i with
        | none => simp [he] at hc
        | some p => exact ⟨_,rfl⟩
    obtain ⟨x,he⟩ := build
    exact ⟨x,(lift_pure_value_cases_l.2.2.2.1 _ _ _ _).mpr ⟨xs,hx,hc,he⟩⟩
  · rintro x t ⟨v,hv⟩
    exact ⟨v,(lift_pure_value_cases_l.2.2.2.2.1 _ _ _ _).mpr hv⟩
  · rintro x l ⟨v,hv⟩
    exact ⟨v,(lift_pure_value_cases_l.2.2.2.2.2 _ _ _ _).mpr hv⟩

/- HOL4: (∀v w. R v w ⇒ R' v w) ∧ lift_env_rel R fvs ren env env' ⇒
  lift_env_rel R' fvs ren env env' -/
theorem lift_env_rel_mono : (∀ v w, R v w → R' v w) ∧ lift_env_rel R fvs ren env env' →
  lift_env_rel R' fvs ren env env' := by
  rintro ⟨hm, hc, hl, hs⟩
  exact ⟨hc, fun m x => Aux.M8PartA.optrel_mono hm (hl m x),
    fun x hx => Aux.M8PartA.optrel_mono hm (hs x hx)⟩

/- HOL4: lift_renaming_wf ren used ⇒ lift_renaming_wf (delete_all names ren) used -/
theorem lift_renaming_wf_delete_all : lift_renaming_wf ren used → lift_renaming_wf (delete_all names ren) used := by
  intro h
  have hl : ∀ x y, FLOOKUP (delete_all names ren) x = some y → FLOOKUP ren x = some y := by
    intro x y heq
    rw [delete_all_lookup] at heq
    split at heq
    · contradiction
    · exact heq
  exact ⟨fun x y heq => h.1 x y (hl x y heq),
    fun x z y heq => h.2 x z y ⟨hl x y heq.1, hl z y heq.2⟩⟩

/- HOL4: lift_renaming_wf ren used ⇒ lift_renaming_wf (fdomsub ren name) used -/
theorem lift_renaming_wf_fdomsub : lift_renaming_wf ren used → lift_renaming_wf (fdomsub ren name) used := by
  exact lift_renaming_wf_delete_all (names := [name])

/- HOL4: lift_renaming_wf ren used ∧ FDOM used ⊆ FDOM used1 ⇒
  lift_renaming_wf ren used1 -/
theorem lift_renaming_wf_used_subset : lift_renaming_wf ren used ∧ SUBSET (FDOM used) (FDOM used1) →
  lift_renaming_wf ren used1 := by
  rintro ⟨⟨hdom, hinj⟩, hsub⟩
  exact ⟨fun x y h => hsub y (hdom x y h), hinj⟩

/- HOL4: lift_renaming_wf ren used ∧ renamed ∉ FDOM used ∧
  renamed ∈ FDOM used1 ∧ FDOM used ⊆ FDOM used1 ⇒
  lift_renaming_wf (ren |+ (name,renamed)) used1 -/
theorem lift_renaming_wf_update : lift_renaming_wf ren used ∧ ¬ FDOM used renamed ∧
  FDOM used1 renamed ∧ SUBSET (FDOM used) (FDOM used1) →
  lift_renaming_wf (FUPDATE ren (name,renamed)) used1 := by
  rintro ⟨h, hnew, hused, hsub⟩
  constructor
  · intro x y heq
    by_cases hx : x = name
    · simp [FLOOKUP, FUPDATE, hx] at heq
      simpa [← heq] using hused
    · exact hsub y (h.1 x y (by simpa [FLOOKUP, FUPDATE, hx] using heq))
  · intro x z y ⟨hx, hz⟩
    by_cases hxn : x = name <;> by_cases hzn : z = name
    · exact hxn.trans hzn.symm
    · subst x
      have hy : renamed = y := by simpa [FLOOKUP, FUPDATE] using hx
      have hz' : FLOOKUP ren z = some y := by simpa [FLOOKUP, FUPDATE, hzn] using hz
      apply False.elim
      apply hnew
      rw [hy]
      exact h.1 z y hz'
    · subst z
      have hy : renamed = y := by simpa [FLOOKUP, FUPDATE] using hz
      have hx' : FLOOKUP ren x = some y := by simpa [FLOOKUP, FUPDATE, hxn] using hx
      apply False.elim
      apply hnew
      rw [hy]
      exact h.1 x y hx'
    · exact h.2 x z y ⟨by simpa [FLOOKUP, FUPDATE, hxn] using hx,
        by simpa [FLOOKUP, FUPDATE, hzn] using hz⟩

/- HOL4: (∀v w. R v w ⇒ R' v w) ∧
  lift_scope R captures bound ren st source global locals ⇒
  lift_scope R' captures bound ren st source global locals -/
theorem lift_scope_mono : (∀ v w, R v w → R' v w) ∧
  lift_scope R captures bound ren st source global locals →
  lift_scope R' captures bound ren st source global locals := by
  rintro ⟨hm, hw, he₁, he₂, hrest⟩
  exact ⟨hw, lift_env_rel_mono ⟨hm, he₁⟩, lift_env_rel_mono ⟨hm, he₂⟩, hrest⟩

/- HOL4: lift_scope R captures bound ren st source global locals ⇒ source.c = global.c -/
theorem lift_scope_constructors : lift_scope R captures bound ren st source global locals → source.c = global.c := by
  exact fun h => h.2.1.1

/- HOL4: (∀v w. R v w ⇒ R' v w) ∧
  lift_function_certificate R source x e target e' ⇒
  lift_function_certificate R' source x e target e' -/
theorem lift_function_certificate_mono : (∀ v w, R v w → R' v w) ∧
  lift_function_certificate R source x e target e' →
  lift_function_certificate R' source x e target e' := by
  rintro ⟨hm,a,k,f,b,r,n,ds,u,m,ys,w,base,ini,last,ls,
    h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,⟨hw,he,hg,hrest⟩,ht⟩
  refine ⟨a,k,f,b,r,n,ds,u,m,ys,w,base,ini,last,ls,
    h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,⟨hw,?_,?_,hrest⟩,ht⟩
  · exact ⟨he.1,fun m i => Aux.M8PartA.optrel_mono hm (he.2.1 m i),
      fun x hx => Aux.M8PartA.optrel_mono hm (he.2.2 x hx)⟩
  · exact ⟨hg.1,fun m i => Aux.M8PartA.optrel_mono hm (hg.2.1 m i),
      fun x hx => Aux.M8PartA.optrel_mono hm (hg.2.2 x hx)⟩

/- HOL4: ∀ds env target. lift_global_decs ds env target ⇒ target.c = env.c -/
theorem lift_global_decs_constructors : ∀ ds env target, lift_global_decs ds env target → target.c = env.c := by
  intro ds env target h
  induction h with
  | nil => rfl
  | valDecl _ _ _ ih => exact ih
  | recDecl _ _ _ ih => exact ih

/- HOL4: (∀v w. R v w ⇒ R' v w) ∧
  lift_rec_certificate R source funs target funs' ren ⇒
  lift_rec_certificate R' source funs target funs' ren -/
theorem lift_rec_certificate_mono : (∀ v w, R v w → R' v w) ∧
  lift_rec_certificate R source funs target funs' ren →
  lift_rec_certificate R' source funs target funs' ren := by
  rintro ⟨hm,ts,k,f,b,n,ds,u,m,ys,w,base,ini,last,ls,
    h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,⟨hw,he,hg,hrest⟩,ht⟩
  refine ⟨ts,k,f,b,n,ds,u,m,ys,w,base,ini,last,ls,
    h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,⟨hw,?_,?_,hrest⟩,ht⟩
  · exact ⟨he.1,fun m i => Aux.M8PartA.optrel_mono hm (he.2.1 m i),
      fun x hx => Aux.M8PartA.optrel_mono hm (he.2.2 x hx)⟩
  · exact ⟨hg.1,fun m i => Aux.M8PartA.optrel_mono hm (hg.2.1 m i),
      fun x hx => Aux.M8PartA.optrel_mono hm (hg.2.2 x hx)⟩

/- HOL4: lift_rec_certificate R source funs target funs' ren ⇒
  source.c = target.c ∧
  EVERY (λ(f,x,e). check_exp_constructors source.c e) funs ∧
  EVERY (λ(f,x,e). check_exp_constructors target.c e) funs' -/
theorem lift_rec_certificate_constructors : lift_rec_certificate R source funs target funs' ren →
  source.c = target.c ∧
  EVERY (fun (f,x,e) => check_exp_constructors source.c e) funs ∧
  EVERY (fun (f,x,e) => check_exp_constructors target.c e) funs' := by
  rintro ⟨ts,k,f,b,n,ds,u,m,ys,w,base,ini,last,ls,_,ho,_,_,_,_,_,_,hi,hl,ht,_,hc,hsc,_⟩
  have same : ∀ ds s t, lift_global_decs ds s t → s.c = t.c := by
    intro ds s t h
    induction h with
    | nil => rfl
    | valDecl _ _ _ ih => exact ih
    | recDecl _ _ _ ih => exact ih
  refine ⟨hsc.2.2.1.1.trans ((same _ _ _ hi).symm.trans ((same _ _ _ hl).trans ht.symm)),?_,hc⟩
  suffices aux : ∀ fs : Funs,
      EVERY (fun z => source_dce.no_Open z.2.2 ∧ check_exp_constructors source.c z.2.2) fs →
      EVERY (fun z => check_exp_constructors source.c z.2.2) fs from aux funs ho
  intro fs
  induction fs with
  | nil => intro; trivial
  | cons z zs ih => exact fun h => ⟨h.1.2,ih h.2⟩

theorem _root_.Aux.M8PartA.cert_args (h : lift_rec_certificate R source funs target funs' ren) :
    funs'.map (fun z => z.2.1) = funs.map (fun z => z.2.1) := by
  obtain ⟨ts,k,f,b,n,ds,u,m,ys,w,base,ini,last,ls,ha,_,_,_,hl,_,_,hf,_⟩ := h
  have h1 := lift_funs_bindings_prefix _ _ _ _ _ _ _ hf
  have h2 := annotate_LENGTH.2.2 _ _ _ _ _ ha
  rw [h2] at h1
  replace h1 : funs'.map (fun (f,x,e) => (f,x)) =
    List.take funs.length (ZIP (funs'.map Prod.fst,funs.map fun z => z.2.1)) := h1
  suffices key : ∀ (funs funs' : Funs),
      LIST_REL (fun x y => rename_var ren (Short x) = Short y) (funs.map Prod.fst) (funs'.map Prod.fst) →
      funs'.map (fun (f,x,e) => (f,x)) =
        List.take funs.length (ZIP (funs'.map Prod.fst,funs.map fun z => z.2.1)) →
      funs'.map (fun z => z.2.1) = funs.map (fun z => z.2.1) from key _ _ hl h1
  clear hl h1 hf ha h2
  intro funs
  induction funs with
  | nil =>
    intro funs' hl _
    cases funs' with
    | nil => rfl
    | cons => cases hl
  | cons a fs ih =>
    intro funs' hl h1
    cases funs' with
    | nil => cases hl
    | cons c gs =>
      simp only [List.map_cons,ZIP,List.length_cons,List.take_succ_cons,List.cons.injEq,Prod.mk.injEq] at h1 ⊢
      exact ⟨h1.1.2,ih _ hl.2 h1.2⟩

/- HOL4: lift_rec_certificate R source funs target funs' ren ⇒
  LIST_REL (λentry entry'.
    rename_var ren (Short (FST entry)) =
      (Short (FST entry'):(mlstring,mlstring) id) ∧
    FST (SND entry) = FST (SND entry')) funs funs' -/
theorem lift_rec_certificate_function_names : lift_rec_certificate R source funs target funs' ren →
  LIST_REL (fun entry entry' =>
    rename_var ren (Short entry.1) = Short entry'.1 ∧ entry.2.1 = entry'.2.1) funs funs'  := by
  intro h
  have ha := Aux.M8PartA.cert_args h
  have hl : LIST_REL (fun x y => rename_var ren (Short x) = Short y) (funs.map Prod.fst) (funs'.map Prod.fst) := by
    obtain ⟨ts,k,f,b,n,ds,u,m,ys,w,base,ini,last,ls,_,_,_,_,hl,_⟩ := h
    exact hl
  clear h
  induction funs generalizing funs' with
  | nil => cases funs' with
    | nil => trivial
    | cons => cases hl
  | cons a fs ih =>
    cases funs' with
    | nil => cases hl
    | cons c gs =>
      simp only [List.map_cons,List.cons.injEq] at ha
      exact ⟨⟨hl.1,ha.1.symm⟩,ih ha.2 hl.2⟩

/- HOL4: lift_runtime_env R env env' ⇔
  env.c = env'.c ∧ nsAll2 (λid. R) env.v env'.v -/
theorem lift_runtime_env_namespace : lift_runtime_env R env env' ↔
  env.c = env'.c ∧ nsAll2 (fun i => R) env.v env'.v := by
  constructor
  · rintro ⟨hc,hp,hi⟩
    refine ⟨hc,⟨?_,fun p => (hp p).mpr⟩,?_,fun p => (hp p).mp⟩
    · intro i x hx
      specialize hi i
      rw [hx] at hi
      cases hy : nsLookup env'.v i <;> simp_all [OPTREL]
    · intro i y hy
      specialize hi i
      rw [hy] at hi
      cases hx : nsLookup env.v i <;> simp_all [OPTREL]
  · rintro ⟨hc,⟨h₁,h₂⟩,h₃,h₄⟩
    refine ⟨hc,fun p => ⟨h₄ p,h₂ p⟩,?_⟩
    intro i
    cases hx : nsLookup env.v i with
    | some x =>
      obtain ⟨y,hy,h⟩ := h₁ i x hx
      rw [hy]
      exact h
    | none =>
      cases hy : nsLookup env'.v i with
      | none => trivial
      | some y =>
        obtain ⟨x,h,_⟩ := h₃ i y hy
        simp [hx] at h

/- HOL4: (∀v w. R v w ⇒ R' v w) ⇒ lift_runtime_env R env env' ⇒
  lift_runtime_env R' env env' -/
theorem lift_runtime_env_mono : (∀ v w, R v w → R' v w) → lift_runtime_env R env env' →
  lift_runtime_env R' env env' := by
  intro hm h
  exact ⟨h.1, h.2.1, fun i => Aux.M8PartA.optrel_mono hm (h.2.2 i)⟩

/- HOL4: (∀v w. R v w ⇒ R' v w) ⇒ lift_closure_certificate R v w ⇒
  lift_closure_certificate R' v w -/
theorem lift_closure_certificate_mono (R R' : VR) (a b : v) : (∀ x y, R x y → R' x y) →
  lift_closure_certificate R a b → lift_closure_certificate R' a b := by
  intro h
  have he : ∀ s t, lift_runtime_env R s t → lift_runtime_env R' s t :=
    fun _ _ hh => ⟨hh.1,hh.2.1,fun i => Aux.M8PartA.optrel_mono h (hh.2.2 i)⟩
  rintro (⟨s,x,e,t,d,ha,hb,hc⟩|⟨s,x,e,t,ha,hb,hc⟩|
    ⟨s,fs,x,t,gs,y,r,ha,hb,hc,hs⟩|⟨s,fs,x,t,ha,hb,hc⟩)
  · exact .inl ⟨s,x,e,t,d,ha,hb,lift_function_certificate_mono ⟨h,hc⟩⟩
  · exact .inr (.inl ⟨s,x,e,t,ha,hb,he _ _ hc⟩)
  · exact .inr (.inr (.inl ⟨s,fs,x,t,gs,y,r,ha,hb,lift_rec_certificate_mono ⟨h,hc⟩,hs⟩))
  · exact .inr (.inr (.inr ⟨s,fs,x,t,ha,hb,he _ _ hc⟩))

/- HOL4: lift_runtime_rel v w ⇔
  lift_value_rel (lift_closure_certificate lift_runtime_rel)
    (lift_runtime_env lift_runtime_rel) v w -/
theorem lift_runtime_rel_unfold (a b : v) : lift_runtime_rel a b ↔
  lift_value_rel (lift_closure_certificate lift_runtime_rel)
    (lift_runtime_env lift_runtime_rel) a b := by
  let F : VR → VR := fun R => lift_value_rel (lift_closure_certificate R) (lift_runtime_env R)
  have mono : ∀ R S : VR, (∀ x y, R x y → S x y) → ∀ x y, F R x y → F S x y := by
    intro R S h x y
    exact lift_value_rel_mono _ _ _ _ _ _ ⟨fun a b => lift_closure_certificate_mono _ _ a b h,
      fun _ _ he => ⟨he.1,he.2.1,fun i => Aux.M8PartA.optrel_mono h (he.2.2 i)⟩⟩
  have fold : ∀ x y, F lift_runtime_rel x y → lift_runtime_rel x y := by
    intro x y hx R h
    exact h _ _ (mono _ R (fun _ _ hr => hr R h) _ _ hx)
  exact ⟨fun h => h (F lift_runtime_rel) (mono _ _ fold),fold a b⟩

/- HOL4: lift_value_rel (lift_closure_certificate lift_runtime_rel)
    (lift_runtime_env lift_runtime_rel) = lift_runtime_rel -/
theorem lift_runtime_rel_value_rel : lift_value_rel (lift_closure_certificate lift_runtime_rel)
    (lift_runtime_env lift_runtime_rel) = lift_runtime_rel := by
  funext x y
  exact propext (lift_runtime_rel_unfold x y).symm

/- HOL4: (lift_runtime_rel (Litv lit) value ⇔ value = Litv lit) ∧
  (lift_runtime_rel (Loc b loc) value ⇔ value = Loc b loc) ∧
  (lift_runtime_rel (Conv stamp xs) value ⇔
    ∃ys. value = Conv stamp ys ∧ LIST_REL lift_runtime_rel xs ys) ∧
  (lift_runtime_rel (Vectorv xs) value ⇔
    ∃ys. value = Vectorv ys ∧ LIST_REL lift_runtime_rel xs ys) ∧
  (lift_runtime_rel (Closure env x e) value ⇔
    ∃env' x' e'. value = Closure env' x' e' ∧
      lift_closure_certificate lift_runtime_rel (Closure env x e) (Closure env' x' e')) ∧
  (lift_runtime_rel (Recclosure env funs f) value ⇔
    ∃env' funs' f'. value = Recclosure env' funs' f' ∧
      lift_closure_certificate lift_runtime_rel
        (Recclosure env funs f) (Recclosure env' funs' f')) ∧
  (lift_runtime_rel (Env env id) value ⇔
    ∃env'. value = Env env' id ∧ lift_runtime_env lift_runtime_rel env env') -/
theorem lift_runtime_rel_cases_l :
  (∀ (lit : ast.lit) (value : v), lift_runtime_rel (Litv lit) value ↔ value = Litv lit) ∧
  (∀ (b : Prop) (loc : Nat) (value : v), lift_runtime_rel (Loc b loc) value ↔ value = Loc b loc) ∧
  (∀ (stamp : Option semanticPrimitives.stamp) (xs : List v) (value : v), lift_runtime_rel (Conv stamp xs) value ↔
    ∃ ys, value = Conv stamp ys ∧ LIST_REL lift_runtime_rel xs ys) ∧
  (∀ (xs : List v) (value : v), lift_runtime_rel (Vectorv xs) value ↔
    ∃ ys, value = Vectorv ys ∧ LIST_REL lift_runtime_rel xs ys) ∧
  (∀ (env : EnvV) (x : varN) (e : exp) (value : v), lift_runtime_rel (Closure env x e) value ↔
    ∃ env' x' e', value = Closure env' x' e' ∧ lift_closure_certificate lift_runtime_rel
      (Closure env x e) (Closure env' x' e')) ∧
  (∀ (env : EnvV) (funs : Funs) (f : varN) (value : v), lift_runtime_rel (Recclosure env funs f) value ↔
    ∃ env' funs' f', value = Recclosure env' funs' f' ∧ lift_closure_certificate lift_runtime_rel
      (Recclosure env funs f) (Recclosure env' funs' f')) ∧
  (∀ (env : EnvV) (id : Nat × Nat) (value : v), lift_runtime_rel (Env env id) value ↔
    ∃ env', value = Env env' id ∧ lift_runtime_env lift_runtime_rel env env') := by
  obtain ⟨hl,hp,hc,hw,hf,hr,he⟩ := lift_value_rel_cases_l
  let C := lift_closure_certificate lift_runtime_rel
  let E := lift_runtime_env lift_runtime_rel
  have h : lift_value_rel C E = lift_runtime_rel := lift_runtime_rel_value_rel
  simpa only [h] using And.intro (hl C E) (And.intro (hp C E) (And.intro (hc C E)
    (And.intro (hw C E) (And.intro (hf C E) (And.intro (hr C E) (he C E))))))

/- HOL4: (∀v. v ∈ sem_envSET env ⇒ R v v) ⇒ lift_runtime_env R env env -/
theorem lift_runtime_env_self : (∀ value, value ∈ namespaceSET3 env.v → R value value) →
  lift_runtime_env R env env := by
  intro h
  refine ⟨rfl,fun _ => Iff.rfl,?_⟩
  intro i
  cases he : nsLookup env.v i with
  | none => trivial
  | some x => exact h x (namespaceProps.nsLookup_namespaceSET3 _ _ _ he)

/- HOL4: lift_runtime_rel value value -/
theorem lift_runtime_rel_refl : lift_runtime_rel value value := by
  have aux : ∀ (ns : «namespace» modN varN v) x, namespaceSET3 ns x →
      sizeOf x < sizeOf ns := by
    intro ns
    induction ns using (_root_.measure (sizeOf : «namespace» modN varN v → Nat)).wf.induction with
    | h ns ih =>
      rcases ns with ⟨xs,ms⟩
      intro x hx
      rw [namespaceSET3] at hx
      rcases hx with ⟨_,⟨⟨k,y⟩,rfl,hm⟩,he|hf⟩|⟨⟨k,t⟩,hm,ht⟩
      · change x = y at he
        subst y
        have h := List.sizeOf_lt_of_mem (show (k,x) ∈ xs from hm)
        simp at h ⊢
        omega
      · cases hf
      · have h := List.sizeOf_lt_of_mem hm
        have hl : sizeOf t < sizeOf (Bind xs ms) := by simp at h ⊢; omega
        exact Nat.lt_trans (ih t hl x ht) hl
  obtain ⟨hl,hp,hc,hw,hf,hr,he⟩ := lift_runtime_rel_cases_l
  induction value using (_root_.measure (sizeOf : v → Nat)).wf.induction with
  | h a ih =>
    have henv : ∀ s : EnvV, sizeOf s < sizeOf a → lift_runtime_env lift_runtime_rel s s := by
      rintro ⟨ns,c⟩ h
      apply lift_runtime_env_self
      intro x hx
      apply ih
      have hm := aux ns x hx
      change sizeOf x < sizeOf a
      simp at h
      omega
    have hlist : ∀ xs : List v, sizeOf xs < sizeOf a → LIST_REL lift_runtime_rel xs xs := by
      intro xs
      induction xs with
      | nil => intro; trivial
      | cons x xs ht =>
        intro h
        simp at h
        exact ⟨ih x (show sizeOf x < sizeOf a by omega),ht (by omega)⟩
    cases a with
    | Litv l => exact (hl _ _).mpr rfl
    | Loc p i => exact (hp _ _ _).mpr rfl
    | Conv c xs => exact (hc _ _ _).mpr ⟨xs,rfl,hlist xs (by simp <;> omega)⟩
    | Vectorv xs => exact (hw _ _).mpr ⟨xs,rfl,hlist xs (by simp <;> omega)⟩
    | Closure s x e =>
      exact (hf _ _ _ _).mpr ⟨s,x,e,rfl,.inr (.inl ⟨s,x,e,s,rfl,rfl,henv s (by simp <;> omega)⟩)⟩
    | Recclosure s fs x =>
      exact (hr _ _ _ _).mpr ⟨s,fs,x,rfl,.inr (.inr (.inr ⟨s,fs,x,s,rfl,rfl,henv s (by simp <;> omega)⟩))⟩
    | Env s i => exact (he _ _ _).mpr ⟨s,rfl,henv s (by simp <;> omega)⟩

/- HOL4: lift_runtime_env lift_runtime_rel env env -/
theorem lift_runtime_env_refl : lift_runtime_env lift_runtime_rel env env := by
  exact lift_runtime_env_self (fun _ _ => lift_runtime_rel_refl)

/- HOL4: lift_runtime_env R env env' ∧ R value value' ⇒
  lift_runtime_env R (env with v := nsBind name value env.v)
    (env' with v := nsBind name value' env'.v) -/
theorem lift_runtime_env_bind : lift_runtime_env R env env' ∧ R value value' →
  lift_runtime_env R {env with v := nsBind name value env.v}
    {env' with v := nsBind name value' env'.v} := by
  rcases env with ⟨⟨xs,ms⟩,c⟩
  rcases env' with ⟨⟨ys,ns⟩,d⟩
  rintro ⟨⟨hc,hp,hi⟩,hv⟩
  refine ⟨hc,?_,?_⟩
  · intro p
    cases p with
    | nil => simp [nsLookupMod]
    | cons m p => exact hp (m::p)
  · intro i
    cases i with
    | Long m i => exact hi (Long m i)
    | Short x =>
      by_cases h : x = name
      · subst x
        simp [nsBind,nsLookup,ALOOKUP,OPTREL,hv]
      · simpa [nsBind,nsLookup,ALOOKUP,h,Ne.symm h] using hi (Short x)

/- HOL4: lift_runtime_env lift_runtime_rel env env' ⇒
  lift_runtime_env lift_runtime_rel
    (env with v := build_rec_env funs env env.v)
    (env' with v := build_rec_env funs env' env'.v) -/
theorem lift_runtime_env_build_rec_env : lift_runtime_env lift_runtime_rel env env' →
  lift_runtime_env lift_runtime_rel
    {env with v := build_rec_env funs env env.v}
    {env' with v := build_rec_env funs env' env'.v} := by
  intro h
  have hr : ∀ x, lift_runtime_rel (Recclosure env funs x) (Recclosure env' funs x) :=
    fun x => (lift_runtime_rel_cases_l.2.2.2.2.2.1 _ _ _ _).mpr
      ⟨_,_,_,rfl,.inr (.inr (.inr ⟨_,_,_,_,rfl,rfl,h⟩))⟩
  unfold build_rec_env FOLDR
  generalize funs = fs at *
  have aux : ∀ xs : Funs, lift_runtime_env lift_runtime_rel
      {env with v := xs.foldr (fun p s => nsBind p.1 (Recclosure env fs p.1) s) env.v}
      {env' with v := xs.foldr (fun p s => nsBind p.1 (Recclosure env' fs p.1) s) env'.v} := by
    intro xs
    induction xs with
    | nil => exact h
    | cons p xs ih => exact lift_runtime_env_bind ⟨ih,hr p.1⟩
  exact aux fs

/- HOL4: sv_rel lift_runtime_rel stored stored -/
theorem lift_runtime_store_refl : sv_rel lift_runtime_rel stored stored := by
  cases stored with
  | Varray xs =>
    change LIST_REL lift_runtime_rel xs xs
    induction xs with
    | nil => trivial
    | cons x xs ih => exact ⟨lift_runtime_rel_refl,ih⟩
  | _ => simp [sv_rel,lift_runtime_rel_refl]

/- HOL4: D s.eval_state s.eval_state ⇒
  lift_state_rel lift_runtime_rel D (s:'ffi evalSem$state) s -/
theorem lift_runtime_state_refl : D s.eval_state s.eval_state →
  lift_state_rel lift_runtime_rel D (s: evalSem.state ffi) s := by
  intro h
  refine ⟨rfl,rfl,rfl,rfl,rfl,h,?_⟩
  generalize s.refs = xs
  induction xs with
  | nil => trivial
  | cons x xs ih => exact ⟨lift_runtime_store_refl,ih⟩

/- HOL4: (lift_global_decs [] env target ⇔ target = env) ∧
  (lift_global_decs (d::ds) env target ⇔
    (∃name e value.
      d = Dlet NoLocs (Pvar name) e ∧
      lift_pure_value env e value ∧ check_exp_constructors env.c e ∧
      lift_global_decs ds (env with v := nsBind name value env.v) target) ∨
    (∃funs.
      d = Dletrec NoLocs funs ∧ ALL_DISTINCT (MAP FST funs) ∧
      EVERY (λ(f,x,e). check_exp_constructors env.c e) funs ∧
      lift_global_decs ds (env with v := build_rec_env funs env env.v) target)) -/
theorem lift_global_decs_list_cases :
  (lift_global_decs [] env target ↔ target = env) ∧
  (lift_global_decs (d::ds) env target ↔
    (∃ name e value, d = Dlet NoLocs (Pvar name) e ∧ lift_pure_value env e value ∧
      check_exp_constructors env.c e ∧ lift_global_decs ds {env with v := nsBind name value env.v} target) ∨
    (∃ funs, d = Dletrec NoLocs funs ∧ ALL_DISTINCT (funs.map Prod.fst) ∧
      EVERY (fun z => check_exp_constructors env.c z.2.2) funs ∧
      lift_global_decs ds {env with v := build_rec_env funs env env.v} target)) := by
  constructor
  · constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .nil
  · constructor
    · intro h
      cases h with
      | valDecl hv hc hs => exact .inl ⟨_,_,_,rfl,hv,hc,hs⟩
      | recDecl hd hc hs => exact .inr ⟨_,rfl,hd,hc,hs⟩
    · rintro (⟨_,_,_,rfl,hv,hc,hs⟩|⟨_,rfl,hd,hc,hs⟩)
      · exact .valDecl hv hc hs
      · exact .recDecl hd hc hs

/- HOL4: ∀xs ys env target.
    lift_global_decs (xs ++ ys) env target ⇔
    ∃middle. lift_global_decs xs env middle ∧ lift_global_decs ys middle target -/
theorem lift_global_decs_append_iff : ∀ xs ys env target,
    lift_global_decs (xs ++ ys) env target ↔
    ∃ middle, lift_global_decs xs env middle ∧ lift_global_decs ys middle target := by
  intro xs
  induction xs with
  | nil =>
    intro ys s t
    constructor
    · exact fun h => ⟨s,.nil,h⟩
    · rintro ⟨m,hm,h⟩; cases hm; exact h
  | cons d xs ih =>
    intro ys s t
    constructor
    · intro h
      cases h with
      | valDecl hv hc hs =>
        obtain ⟨m,hm,ht⟩ := (ih _ _ _).mp hs
        exact ⟨m,.valDecl hv hc hm,ht⟩
      | recDecl hd hc hs =>
        obtain ⟨m,hm,ht⟩ := (ih _ _ _).mp hs
        exact ⟨m,.recDecl hd hc hm,ht⟩
    · rintro ⟨m,hm,ht⟩
      cases hm with
      | valDecl hv hc hs => exact .valDecl hv hc ((ih _ _ _).mpr ⟨m,hs,ht⟩)
      | recDecl hd hc hs => exact .recDecl hd hc ((ih _ _ _).mpr ⟨m,hs,ht⟩)

/- HOL4: lift_funs bound ren st ((name,arg)::fs) (tree::trees) =
    let (body,middle) = lift_function_body bound ren st arg tree in
    let (funs,final) = lift_funs bound ren middle fs trees in
      ((name,arg,body)::funs,final) -/
theorem lift_funs_cons : lift_funs bound ren st ((name,arg)::fs) (tree::trees) =
    let r := lift_function_body bound ren st arg tree
    let q := lift_funs bound ren r.2 fs trees
    ((name,arg,r.1)::q.1,q.2) := by
  rw [lift_funs]
  simp only [lift_function_body]

/- HOL4: ∀fs trees bound ren st funs final index.
    lift_funs bound ren st fs trees = (funs,final) ∧
    LENGTH fs ≤ LENGTH trees ∧ index < LENGTH fs ⇒
    ∃before after.
      lift_state_extends st before ∧ lift_state_extends after final ∧
      lift_funs bound ren st (TAKE index fs) (TAKE index trees) =
        (TAKE index funs,before) ∧
      lift_function_body bound ren before (SND (EL index fs)) (EL index trees) =
        (SND (SND (EL index funs)),after) ∧
      lift_funs bound ren after (DROP (SUC index) fs) (DROP (SUC index) trees) =
        (DROP (SUC index) funs,final) -/
theorem lift_funs_body_trace : ∀ fs trees bound ren st funs final index,
    lift_funs bound ren st fs trees = (funs,final) ∧
    LENGTH fs ≤ LENGTH trees ∧ index < LENGTH fs →
    ∃ before after,
      lift_state_extends st before ∧ lift_state_extends after final ∧
      lift_funs bound ren st (TAKE index fs) (TAKE index trees) =
        (TAKE index funs,before) ∧
      lift_function_body bound ren before (Prod.snd (EL index fs)) (EL index trees) =
        (Prod.snd (Prod.snd (EL index funs)),after) ∧
      lift_funs bound ren after (DROP (Nat.succ index) fs) (DROP (Nat.succ index) trees) =
        (DROP (Nat.succ index) funs,final) := by
  intro fs
  induction fs with
  | nil => rintro ts b r s gs t i ⟨_,_,h⟩; cases h
  | cons p fs ih =>
    rintro (_|⟨a,ts⟩) b r s gs t i ⟨h,hl,hi⟩
    · simp at hl
    rcases p with ⟨name,x⟩
    rw [lift_funs_cons] at h
    obtain ⟨d,s1,hd⟩ : ∃ d s1, lift_function_body b r s x a = (d,s1) := ⟨_,_,rfl⟩
    obtain ⟨hs,s2,ht⟩ : ∃ hs s2, lift_funs b r s1 fs ts = (hs,s2) := ⟨_,_,rfl⟩
    simp only [hd,ht,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    cases i with
    | zero =>
      refine ⟨s,s1,lift_state_extends_refl,lift_exp_state_extends.2.2.2.2 _ _ _ _ _ _ _ ht,?_,?_,?_⟩
      · simp [lift_funs]
      · simpa [EL,HD] using hd
      · simpa using ht
    | succ i =>
      obtain ⟨u,w,h1,h2,h3,h4,h5⟩ := ih ts b r s1 hs s2 i ⟨ht,by simpa using hl,by simpa using hi⟩
      refine ⟨u,w,lift_state_extends_trans ⟨lift_function_body_state_extends hd,h1⟩,h2,?_,?_,?_⟩
      · simp only [TAKE,List.take_succ_cons]
        rw [lift_funs_cons]
        simp only [hd,h3]
      · simpa [EL,TL] using h4
      · simpa using h5

/- HOL4: lift_state_extends (n,ds,used) (n1,ds1,used1) ∧
  lift_global_decs (REVERSE ds1) base target ⇒
  ∃initial extra.
    ds1 = extra ++ ds ∧ lift_global_decs (REVERSE ds) base initial ∧
    lift_global_decs (REVERSE extra) initial target -/
theorem lift_global_decs_state_prefix : lift_state_extends (n,ds,used) (n1,ds1,used1) ∧
  lift_global_decs (REVERSE ds1) base target →
  ∃ initial extra,
    ds1 = extra ++ ds ∧ lift_global_decs (REVERSE ds) base initial ∧
    lift_global_decs (REVERSE extra) initial target := by
  rintro ⟨⟨_,_,extra,h⟩,hg⟩
  change ds1 = extra ++ ds at h
  subst ds1
  simp only [REVERSE,List.reverse_append] at hg
  obtain ⟨s,hs,ht⟩ := (lift_global_decs_append_iff _ _ _ _).mp hg
  exact ⟨s,extra,rfl,hs,ht⟩

/- HOL4: ∀funs t trees limit captures index.
    annotate_funs t funs = (trees,limit,captures) ∧ index < LENGTH funs ⇒
    ∃body_limit body_captures.
      annotate_exp t (SND (SND (EL index funs))) =
        (EL index trees,body_limit,body_captures) ∧
      body_limit ≤ limit ∧ bump (FST (SND (EL index funs))) 0 ≤ limit ∧
      FDOM (fdomsub body_captures (FST (SND (EL index funs)))) ⊆ FDOM captures -/
theorem annotate_funs_body : ∀ funs t trees limit captures index,
    annotate_funs t funs = (trees,limit,captures) ∧ index < LENGTH funs →
    ∃ body_limit body_captures,
      annotate_exp t (Prod.snd (Prod.snd (EL index funs))) =
        (EL index trees,body_limit,body_captures) ∧
      body_limit ≤ limit ∧ bump (Prod.fst (Prod.snd (EL index funs))) 0 ≤ limit ∧
      SUBSET (FDOM (fdomsub body_captures (Prod.fst (Prod.snd (EL index funs))))) (FDOM captures) := by
  intro fs
  induction fs with
  | nil => rintro t ts l c i ⟨_,h⟩; cases h
  | cons p fs ih =>
    rintro t ts l c i ⟨h,hi⟩
    rcases p with ⟨name,x,e⟩
    obtain ⟨a,n,f,ha⟩ : ∃ a n f, annotate_exp t e = (a,n,f) := ⟨_,_,_,rfl⟩
    obtain ⟨bs,m,g,hb⟩ : ∃ bs m g, annotate_funs t fs = (bs,m,g) := ⟨_,_,_,rfl⟩
    rw [annotate_funs,ha,hb] at h
    cases h
    have un : ∀ (u v : Names) z, FDOM (FUNION u v) z ↔ FDOM u z ∨ FDOM v z := by
      intro u v z
      cases h : u.look z <;> simp [FDOM,FUNION,h]
    cases i with
    | zero =>
      have h1 : bump name (bump x n) ≤ max (bump name (bump x n)) m := Nat.le_max_left _ _
      obtain ⟨h2,_⟩ := bump_le_imp h1
      obtain ⟨h3,h4⟩ := bump_le_imp h2
      exact ⟨n,f,ha,h3,h4,fun z hz => (un _ _ z).mpr (.inl hz)⟩
    | succ i =>
      obtain ⟨k,w,h1,h2,h3,h4⟩ := ih t bs m g i ⟨hb,by simpa using hi⟩
      exact ⟨k,w,h1,Nat.le_trans h2 (Nat.le_max_right _ _),Nat.le_trans h3 (Nat.le_max_right _ _),
        fun z hz => (un _ _ z).mpr (.inr (h4 z hz))⟩

/- HOL4: lift_rec_certificate R source funs target funs' ren ∧
  MEM name (MAP FST funs) ∧
  [HOL4 proof text removed]
  MEM renamed (MAP FST funs') -/
theorem lift_rec_certificate_name_membership : lift_rec_certificate R source funs target funs' ren ∧
  MEM name (MAP Prod.fst funs) ∧
  rename_var ren (Short name) = (Short renamed: IdN) →
  MEM renamed (MAP Prod.fst funs') := by
  rintro ⟨⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hl,_⟩,hm,he⟩
  unfold MAP at hm ⊢
  generalize funs.map Prod.fst = xs at hl hm
  generalize funs'.map Prod.fst = ys at hl ⊢
  induction xs generalizing ys with
  | nil => cases hm
  | cons x xs ih =>
    cases ys with
    | nil => cases hl
    | cons y ys =>
      rcases List.mem_cons.mp hm with rfl|ht
      · have hh := hl.1.symm.trans he
        cases hh
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih ht _ hl.2)

/- HOL4: lift_rec_certificate lift_runtime_rel source funs target funs' ren ∧
  MEM name (MAP FST funs) ∧
  [HOL4 proof text removed]
  lift_runtime_rel (Recclosure source funs name) (Recclosure target funs' renamed) -/
theorem lift_rec_certificate_runtime_rel : lift_rec_certificate lift_runtime_rel source funs target funs' ren ∧
  MEM name (MAP Prod.fst funs) ∧
  rename_var ren (Short name) = (Short renamed: IdN) →
  lift_runtime_rel (Recclosure source funs name) (Recclosure target funs' renamed) := by
  intro h
  have hm := lift_rec_certificate_name_membership h
  exact (lift_runtime_rel_cases_l.2.2.2.2.2.1 _ _ _ _).mpr
    ⟨_,_,_,rfl,.inr (.inr (.inl ⟨_,_,_,_,_,_,ren,rfl,rfl,h.1,h.2.1,hm,h.2.2⟩))⟩

/- HOL4: lift_rec_certificate lift_runtime_rel source funs target funs' ren ∧
  annotate_funs [] funs = (trees,limit,captures) ∧
  lift_env_rel lift_runtime_rel (delete_all (MAP FST funs) captures) ren
    source initial ⇒
  lift_env_rel lift_runtime_rel captures ren
    (source with v := build_rec_env funs source source.v)
    (initial with v := build_rec_env funs' target initial.v) -/
theorem lift_rec_certificate_capture_env :
  lift_rec_certificate lift_runtime_rel source funs target funs' ren ∧
  annotate_funs [] funs = (trees,limit,captures) ∧
  lift_env_rel lift_runtime_rel (delete_all (funs.map Prod.fst) captures) ren source initial →
  lift_env_rel lift_runtime_rel captures ren
    {source with v := build_rec_env funs source source.v}
    {initial with v := build_rec_env funs' target initial.v} := by
  rintro ⟨h,ha,he⟩
  apply lift_env_rel_build_rec_env _ _ _ _ _ _ _ _ (mlit "")
  refine ⟨he,?_⟩
  have hc := h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,ht,_,_,_,_,_,_,_,_,_,_,_,_,_,hm,_⟩ := hc
  rw [ha] at ht
  cases ht
  rintro x y ⟨hx,hr⟩
  exact ⟨hm x y ⟨hx,hr⟩,fun hmem => lift_rec_certificate_runtime_rel ⟨h,hmem,hr⟩⟩

/- HOL4: lift_rec_certificate R source funs target funs' ren ∧ arg ∈ exp_names_funs funs ⇒
  ∀name. name ≠ arg ⇒
    rename_var ren (Short name) ≠ (Short arg:(mlstring,mlstring) id) -/
theorem lift_rec_certificate_argument_shadow : lift_rec_certificate R source funs target funs' ren ∧ arg ∈ exp_names_funs funs →
  ∀ name, name ≠ arg →
    rename_var ren (Short name) ≠ (Short arg: IdN) := by
  rintro ⟨⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h⟩,hm⟩ a ha he
  simp only [rename_var] at he
  cases hh : FLOOKUP ren a <;> rw [hh] at he <;> cases he
  · exact ha rfl
  · exact h a _ ⟨hh,Ne.symm ha⟩ _ hm rfl

/- HOL4: lift_rec_certificate R source funs target funs' ren ∧
  find_recfun name funs = SOME (arg,body) ∧
  rename_var ren (Short name) = (Short name':(mlstring,mlstring) id) ⇒
  ∃index body'.
    index < LENGTH funs ∧ EL index funs = (name,arg,body) ∧
    EL index funs' = (name',arg,body') ∧
    find_recfun name' funs' = SOME (arg,body') -/
theorem lift_rec_certificate_find_recfun_index : lift_rec_certificate R source funs target funs' ren ∧
  find_recfun name funs = some (arg,body) ∧
  rename_var ren (Short name) = (Short name': IdN) →
  ∃ index body',
    index < LENGTH funs ∧ EL index funs = (name,arg,body) ∧
    EL index funs' = (name',arg,body') ∧
    find_recfun name' funs' = some (arg,body') := by
  rintro ⟨h,hf,hn⟩
  have hr := lift_rec_certificate_function_names h
  have hd : ALL_DISTINCT (funs'.map Prod.fst) := by
    obtain ⟨ts,k,f,b,n,ds,u,m,ys,w,base,ini,last,ls,_,_,_,hd,_⟩ := h
    exact hd
  clear h
  suffices ∃ i d, i < LENGTH funs ∧ EL i funs = (name,arg,body) ∧ EL i funs' = (name',arg,d) ∧
      find_recfun name' funs' = some (arg,d) ∧ name' ∈ funs'.map Prod.fst by
    obtain ⟨i,d,h1,h2,h3,h4,_⟩ := this
    exact ⟨i,d,h1,h2,h3,h4⟩
  induction funs generalizing funs' with
  | nil => cases hf
  | cons a fs ih =>
    cases funs' with
    | nil => cases hr
    | cons c gs =>
      rcases a with ⟨x,y,e⟩
      rcases c with ⟨x',y',e'⟩
      obtain ⟨⟨h1,h2⟩,ht⟩ := hr
      simp only at h1 h2
      subst y'
      by_cases hx : x = name
      · subst x
        have he := hn.symm.trans h1
        cases he
        simp only [find_recfun,if_true] at hf
        cases hf
        exact ⟨0,e',by simp,rfl,rfl,by simp [find_recfun],by simp⟩
      · simp only [find_recfun,if_neg hx] at hf
        obtain ⟨i,d,k1,k2,k3,k4,k5⟩ := ih hf ht hd.2
        refine ⟨i+1,d,by simpa using k1,k2,k3,?_,by simp only [List.map_cons,List.mem_cons]; exact .inr k5⟩
        have hne : x' ≠ name' := fun he => hd.1 (by simp only; rw [he]; exact k5)
        simp only [find_recfun,if_neg hne]
        exact k4

/- HOL4: lift_function_certificate R source arg body target body' ∧
  target'.c = target.c ∧
  (∀id. (∀name. id = Short name ⇒ name ∈ (exp_free_names body' DELETE arg)) ⇒
    nsLookup target'.v id = nsLookup target.v id) ⇒
  lift_function_certificate R source arg body target' body' -/
theorem lift_function_certificate_env_cong : lift_function_certificate R source arg body target body' ∧
  target'.c = target.c ∧
  (∀ i, (∀ name, i = Short name → name ∈ DELETE (exp_free_names body') arg) →
    nsLookup target'.v i = nsLookup target.v i) →
  lift_function_certificate R source arg body target' body' := by
  rintro ⟨⟨a,k,f,b,r,n,ds,u,m,ys,w,base,ini,last,ls,h0,h1,h2,h3,h4,h5,h6,h7,h8,hc,hi,he,ht⟩,hd,hg⟩
  refine ⟨a,k,f,b,r,n,ds,u,m,ys,w,base,ini,last,ls,h0,h1,h2,h3,h4,h5,h6,h7,h8,hd.trans hc,fun i h => (hg i h).trans (hi i h),?_,ht⟩
  rw [hd]
  exact he

/- HOL4: lift_rec_certificate R source funs target funs' ren ∧
  target'.c = target.c ∧
  (∀id. (∀name. id = Short name ⇒
      name ∈ (exp_free_names_funs funs' DIFF set (MAP FST funs'))) ⇒
    nsLookup target'.v id = nsLookup target.v id) ⇒
  lift_rec_certificate R source funs target' funs' ren -/
theorem lift_rec_certificate_env_cong : lift_rec_certificate R source funs target funs' ren ∧
  target'.c = target.c ∧
  (∀ i, (∀ name, i = Short name → name ∈ DIFF (exp_free_names_funs funs') (LIST_TO_SET (funs'.map Prod.fst))) →
    nsLookup target'.v i = nsLookup target.v i) →
  lift_rec_certificate R source funs target' funs' ren := by
  rintro ⟨⟨ts,k,f,b,n,ds,u,m,ys,w,base,ini,last,ls,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,hc,hi,he,ht⟩,hd,hg⟩
  refine ⟨ts,k,f,b,n,ds,u,m,ys,w,base,ini,last,ls,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,hd.trans hc,fun i h => (hg i h).trans (hi i h),?_,ht⟩
  rw [hd]
  exact he

/- HOL4: lift_decs_avoid names (xs ++ ys) ⇔
  lift_decs_avoid names xs ∧ lift_decs_avoid names ys -/
theorem lift_decs_avoid_append : lift_decs_avoid names (xs ++ ys) ↔
  lift_decs_avoid names xs ∧ lift_decs_avoid names ys := by
  constructor
  · rintro ⟨hv, hr⟩
    exact ⟨⟨fun l x e h => hv l x e (List.mem_append_left _ h),
        fun l fs x h => hr l fs x ⟨List.mem_append_left _ h.1, h.2⟩⟩,
      ⟨fun l x e h => hv l x e (List.mem_append_right _ h),
        fun l fs x h => hr l fs x ⟨List.mem_append_right _ h.1, h.2⟩⟩⟩
  · rintro ⟨⟨hv₁, hr₁⟩, ⟨hv₂, hr₂⟩⟩
    constructor
    · intro l x e h
      rcases List.mem_append.mp h with h | h
      · exact hv₁ l x e h
      · exact hv₂ l x e h
    · intro l fs x h
      rcases List.mem_append.mp h.1 with hm | hm
      · exact hr₁ l fs x ⟨hm, h.2⟩
      · exact hr₂ l fs x ⟨hm, h.2⟩

/- HOL4: names' ⊆ names ∧ lift_decs_avoid names ds ⇒ lift_decs_avoid names' ds -/
theorem lift_decs_avoid_mono : SUBSET names' names ∧ lift_decs_avoid names ds →
  lift_decs_avoid names' ds := by
  rintro ⟨hsub, hd, hr⟩
  exact ⟨fun l x e hm hn => hd l x e hm (hsub x hn),
    fun l fs x hm hn => hr l fs x hm (hsub x hn)⟩

/- HOL4: lift_decs_avoid names (REVERSE ds) ⇔ lift_decs_avoid names ds -/
theorem lift_decs_avoid_reverse : lift_decs_avoid names (REVERSE ds) ↔ lift_decs_avoid names ds := by
  simp [lift_decs_avoid, REVERSE]

/- HOL4: lift_decs_avoid names [] ∧
  (lift_decs_avoid names (Dlet loc (Pvar name) e::ds) ⇔
    name ∉ names ∧ lift_decs_avoid names ds) ∧
  (lift_decs_avoid names (Dletrec loc funs::ds) ⇔
    DISJOINT (set (MAP FST funs)) names ∧ lift_decs_avoid names ds) -/
theorem lift_decs_avoid_list_cases :
  lift_decs_avoid names [] ∧
  (lift_decs_avoid names (Dlet loc (Pvar name) e::ds) ↔
    ¬ names name ∧ lift_decs_avoid names ds) ∧
  (lift_decs_avoid names (Dletrec loc funs::ds) ↔
    DISJOINT (LIST_TO_SET (funs.map Prod.fst)) names ∧ lift_decs_avoid names ds) := by
  refine ⟨by simp [lift_decs_avoid],?_,?_⟩
  · rw [← List.singleton_append,lift_decs_avoid_append]
    apply and_congr_left
    intro _
    constructor
    · exact fun h => h.1 _ _ _ List.mem_cons_self
    · intro h
      refine ⟨?_,by simp⟩
      intro l x d he
      cases List.mem_singleton.mp he
      exact h
  · rw [← List.singleton_append,lift_decs_avoid_append]
    apply and_congr_left
    intro _
    constructor
    · intro h
      funext x
      apply propext
      exact ⟨fun hp => h.2 loc funs x ⟨List.mem_cons_self,hp.1⟩ hp.2,False.elim⟩
    · intro h
      refine ⟨by simp,?_⟩
      rintro l fs x ⟨he,hx⟩ hn
      cases List.mem_singleton.mp he
      exact Eq.mp (congrFun h x) ⟨hx,hn⟩

/- HOL4: ∀st. lift_state_decs_avoid st st -/
theorem lift_state_decs_avoid_refl : ∀ st, lift_state_decs_avoid st st := by
  intro st
  refine ⟨[], ?_, ?_⟩
  · simp
  · simp [lift_decs_avoid]

/- HOL4: lift_state_decs_avoid st middle ∧ lift_state_decs_avoid middle final ∧
  lift_state_extends st middle ⇒ lift_state_decs_avoid st final -/
theorem lift_state_decs_avoid_trans : lift_state_decs_avoid st middle ∧ lift_state_decs_avoid middle final ∧
  lift_state_extends st middle → lift_state_decs_avoid st final := by
  rintro ⟨⟨xs,hx,h₁,h₂⟩,⟨ys,hy,h₃,h₄⟩,he⟩
  refine ⟨ys ++ xs,by rw [hy,hx,List.append_assoc],?_,?_⟩
  · intro l x e hm hn
    rcases List.mem_append.mp hm with h|h
    · exact h₃ _ _ _ h (he.2.1 _ hn)
    · exact h₁ _ _ _ h hn
  · rintro l fs x ⟨hm,ha⟩ hn
    rcases List.mem_append.mp hm with h|h
    · exact h₄ _ _ _ ⟨h,ha⟩ (he.2.1 _ hn)
    · exact h₂ _ _ _ ⟨h,ha⟩ hn

/- HOL4: lift_state_fresh st ∧ emit_value e st = (result,st') ⇒
  lift_state_decs_avoid st st' -/
theorem emit_value_decs_avoid (st st' : St) (e result : exp) : lift_state_fresh st ∧
  emit_value e st = Prod.mk result st' →
  lift_state_decs_avoid st st' := by
  rcases st with ⟨n,ds,u⟩
  rintro ⟨hs,h⟩
  cases h
  refine ⟨[Dlet NoLocs (Pvar (make_name n)) e],rfl,?_,?_⟩
  · intro l x d hm
    simp at hm
    rcases hm with ⟨rfl,rfl,rfl⟩
    change ¬(FLOOKUP u (make_name n)).isSome
    rw [show FLOOKUP u (make_name n) = none from hs n (Nat.le_refl _)]
    simp
  · simp

/- HOL4: FST (SND st') = FST (SND st) ⇒ lift_state_decs_avoid st st' -/
theorem lift_state_decs_avoid_same_decs : Prod.fst (Prod.snd st') = Prod.fst (Prod.snd st) → lift_state_decs_avoid st st' := by
  intro h
  refine ⟨[], ?_, ?_⟩
  · simpa using h
  · simp [lift_decs_avoid]

/- HOL4: lift_state_decs_avoid st middle ∧
  lift_decs_avoid (FDOM (SND (SND st))) [d] ⇒
  lift_state_decs_avoid st (emit_dec d middle) -/
theorem emit_dec_decs_avoid : lift_state_decs_avoid st middle ∧
  lift_decs_avoid (FDOM (Prod.snd (Prod.snd st))) [d] →
  lift_state_decs_avoid st (emit_dec d middle) := by
  rintro ⟨⟨xs,hx,h₁,h₂⟩,h₃,h₄⟩
  refine ⟨d::xs,by simp [emit_dec,hx],?_,?_⟩
  · intro l x e hm
    rcases List.mem_cons.mp hm with h|h
    · exact h₃ _ _ _ (List.mem_singleton.mpr h)
    · exact h₁ _ _ _ h
  · rintro l fs x ⟨hm,ha⟩
    rcases List.mem_cons.mp hm with h|h
    · exact h₄ _ _ _ ⟨List.mem_singleton.mpr h,ha⟩
    · exact h₂ _ _ _ ⟨h,ha⟩

def _root_.Aux.M8PartA.Step (l : Nat) (s t : St) : Prop :=
  l ≤ s.1 ∧ lift_state_fresh s →
    l ≤ t.1 ∧ lift_state_fresh t ∧ lift_state_extends s t ∧ lift_state_decs_avoid s t

theorem _root_.Aux.M8PartA.Step.trans (h : Aux.M8PartA.Step l s t) (k : Aux.M8PartA.Step l t u) :
    Aux.M8PartA.Step l s u := by
  intro hs
  obtain ⟨h1,h2,h3,h4⟩ := h hs
  obtain ⟨k1,k2,k3,k4⟩ := k ⟨h1,h2⟩
  exact ⟨k1,k2,lift_state_extends_trans ⟨h3,k3⟩,lift_state_decs_avoid_trans ⟨h4,k4,h3⟩⟩

theorem _root_.Aux.M8PartA.Step.refl : Aux.M8PartA.Step l s s :=
  fun h => ⟨h.1,h.2,lift_state_extends_refl,lift_state_decs_avoid_refl s⟩

theorem _root_.Aux.M8PartA.step_value (h : emit_value e s = (d,t)) : Aux.M8PartA.Step l s t := by
  intro hs
  have he := emit_value_extends h
  exact ⟨Nat.le_trans hs.1 he.1,emit_value_state_fresh ⟨hs.2,h⟩,he,emit_value_decs_avoid _ _ _ _ ⟨hs.2,h⟩⟩

theorem _root_.Aux.M8PartA.step_name {d : exp} (hb : bump x 0 ≤ l) (h : choose_name b x s = (y,t)) :
    Aux.M8PartA.Step l s (emit_dec (Dlet NoLocs (Pvar y) d) t) := by
  rcases s with ⟨n,ds,u⟩
  rcases t with ⟨m,es,w⟩
  rintro ⟨hl,hf⟩
  obtain ⟨hn,hd,hy,_,hr⟩ := choose_name_fresh ⟨Nat.le_trans hb hl,hf,h⟩
  subst es
  refine ⟨Nat.le_trans hl hn,hr,lift_state_extends_trans ⟨choose_name_extends h,emit_dec_extends⟩,?_⟩
  apply emit_dec_decs_avoid
  refine ⟨lift_state_decs_avoid_same_decs rfl,?_,by simp⟩
  intro l x e hm
  cases List.mem_singleton.mp hm
  change ¬ (FLOOKUP u y).isSome
  simp [hy]

theorem _root_.Aux.M8PartA.every_mono {α : Type} {P Q : α → Prop} {xs : List α} (h : ∀ x, P x → Q x) (hp : EVERY P xs) :
    EVERY Q xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact ⟨h _ hp.1,ih hp.2⟩

theorem _root_.Aux.M8PartA.zip_names {α β : Type} (xs : List α) (ys : List β) {a : α} (h : a ∈ (ZIP (xs,ys)).map Prod.fst) :
    a ∈ xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [ZIP] at h
  | cons x xs ih =>
    cases ys with
    | nil => simp [ZIP] at h
    | cons y ys =>
      simp only [ZIP,List.map_cons,List.mem_cons] at h ⊢
      exact h.imp id (ih ys)

theorem _root_.Aux.M8PartA.step_names (hb : EVERY (fun x => bump x 0 ≤ l) xs) (h : choose_names b xs s = (ys,t))
    (k : Aux.M8PartA.Step l t u) (hg : ∀ x, x ∈ gs.map Prod.fst → x ∈ ys) :
    Aux.M8PartA.Step l s (emit_dec (Dletrec NoLocs gs) u) := by
  rcases s with ⟨n,ds,v⟩
  rcases t with ⟨m,es,w⟩
  rintro ⟨hl,hf⟩
  obtain ⟨hr,hn,hd,_,_,_,hy,_⟩ := choose_names_fresh _ _ _ _ _ _ _ _ _
    ⟨Aux.M8PartA.every_mono (fun x hx => Nat.le_trans hx hl) hb,hf,h⟩
  subst es
  obtain ⟨k1,k2,k3,k4⟩ := k ⟨Nat.le_trans hl hn,hr⟩
  have hx := choose_names_extends _ _ _ _ _ h
  refine ⟨k1,k2,lift_state_extends_trans ⟨hx,lift_state_extends_trans ⟨k3,emit_dec_extends⟩⟩,?_⟩
  apply emit_dec_decs_avoid
  have h0 : lift_state_decs_avoid (n,ds,v) (m,ds,w) := lift_state_decs_avoid_same_decs rfl
  refine ⟨lift_state_decs_avoid_trans ⟨h0,k4,hx⟩,by simp,?_⟩
  rintro l fs x ⟨hm,hx⟩
  cases List.mem_singleton.mp hm
  change ¬ (FLOOKUP v x).isSome
  simp [hy x (hg x hx)]

/- HOL4: (∀mode bound ren st tree e st1.
    lift_exp mode bound ren st tree = (e,st1) ∧
    tree_names_bounded limit tree ∧ limit ≤ FST st ∧ lift_state_fresh st ⇒
    lift_state_fresh st1 ∧ lift_state_decs_avoid st st1) ∧
  (∀mode bound ren st tree e st1.
    lower_exp mode bound ren st tree = (e,st1) ∧
    tree_names_bounded limit tree ∧ limit ≤ FST st ∧ lift_state_fresh st ⇒
    lift_state_fresh st1 ∧ lift_state_decs_avoid st st1) ∧
  (∀mode bound ren st trees es st1.
    lift_exps mode bound ren st trees = (es,st1) ∧
    EVERY (tree_names_bounded limit) trees ∧ limit ≤ FST st ∧ lift_state_fresh st ⇒
    lift_state_fresh st1 ∧ lift_state_decs_avoid st st1) ∧
  (∀mode bound ren st ps trees pes st1.
    lift_pes mode bound ren st ps trees = (pes,st1) ∧
    EVERY (tree_names_bounded limit) trees ∧ limit ≤ FST st ∧ lift_state_fresh st ⇒
    lift_state_fresh st1 ∧ lift_state_decs_avoid st st1) ∧
  (∀bound ren st fs trees funs st1.
    lift_funs bound ren st fs trees = (funs,st1) ∧
    EVERY (tree_names_bounded limit) trees ∧ limit ≤ FST st ∧ lift_state_fresh st ⇒
    lift_state_fresh st1 ∧ lift_state_decs_avoid st st1) -/
theorem lift_exp_fresh : (∀ mode bound ren st tree e st1,
    lift_exp mode bound ren st tree = (e,st1) ∧
    tree_names_bounded limit tree ∧ limit ≤ Prod.fst st ∧ lift_state_fresh st →
    lift_state_fresh st1 ∧ lift_state_decs_avoid st st1) ∧
  (∀ mode bound ren st tree e st1,
    lower_exp mode bound ren st tree = (e,st1) ∧
    tree_names_bounded limit tree ∧ limit ≤ Prod.fst st ∧ lift_state_fresh st →
    lift_state_fresh st1 ∧ lift_state_decs_avoid st st1) ∧
  (∀ mode bound ren st trees es st1,
    lift_exps mode bound ren st trees = (es,st1) ∧
    EVERY (tree_names_bounded limit) trees ∧ limit ≤ Prod.fst st ∧ lift_state_fresh st →
    lift_state_fresh st1 ∧ lift_state_decs_avoid st st1) ∧
  (∀ mode bound ren st ps trees pes st1,
    lift_pes mode bound ren st ps trees = (pes,st1) ∧
    EVERY (tree_names_bounded limit) trees ∧ limit ≤ Prod.fst st ∧ lift_state_fresh st →
    lift_state_fresh st1 ∧ lift_state_decs_avoid st st1) ∧
  (∀ bound ren st fs trees funs st1,
    lift_funs bound ren st fs trees = (funs,st1) ∧
    EVERY (tree_names_bounded limit) trees ∧ limit ≤ Prod.fst st ∧ lift_state_fresh st →
    lift_state_fresh st1 ∧ lift_state_decs_avoid st st1) := by
  suffices h : (∀ mode bound ren st tree e st1,
      lift_exp mode bound ren st tree = (e,st1) → tree_names_bounded limit tree → Aux.M8PartA.Step limit st st1) ∧
      (∀ mode bound ren st tree e st1,
      lower_exp mode bound ren st tree = (e,st1) → tree_names_bounded limit tree → Aux.M8PartA.Step limit st st1) ∧
      (∀ mode bound ren st ps trees pes st1,
      lift_pes mode bound ren st ps trees = (pes,st1) → EVERY (tree_names_bounded limit) trees → Aux.M8PartA.Step limit st st1) ∧
      (∀ bound ren st fs trees funs st1,
      lift_funs bound ren st fs trees = (funs,st1) → EVERY (tree_names_bounded limit) trees → Aux.M8PartA.Step limit st st1) ∧
      (∀ mode bound ren st trees es st1,
      lift_exps mode bound ren st trees = (es,st1) → EVERY (tree_names_bounded limit) trees → Aux.M8PartA.Step limit st st1) by
    obtain ⟨h1,h2,h3,h4,h5⟩ := h
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro m b r s t e u hh
      exact ⟨(h1 _ _ _ _ _ _ _ hh.1 hh.2.1 hh.2.2).2.1,(h1 _ _ _ _ _ _ _ hh.1 hh.2.1 hh.2.2).2.2.2⟩
    · intro m b r s t e u hh
      exact ⟨(h2 _ _ _ _ _ _ _ hh.1 hh.2.1 hh.2.2).2.1,(h2 _ _ _ _ _ _ _ hh.1 hh.2.1 hh.2.2).2.2.2⟩
    · intro m b r s t e u hh
      exact ⟨(h5 _ _ _ _ _ _ _ hh.1 hh.2.1 hh.2.2).2.1,(h5 _ _ _ _ _ _ _ hh.1 hh.2.1 hh.2.2).2.2.2⟩
    · intro m b r s p t e u hh
      exact ⟨(h3 _ _ _ _ _ _ _ _ hh.1 hh.2.1 hh.2.2).2.1,(h3 _ _ _ _ _ _ _ _ hh.1 hh.2.1 hh.2.2).2.2.2⟩
    · intro b r s p t e u hh
      exact ⟨(h4 _ _ _ _ _ _ _ hh.1 hh.2.1 hh.2.2).2.1,(h4 _ _ _ _ _ _ _ hh.1 hh.2.1 hh.2.2).2.2.2⟩
  apply lift_exp.mutual_induct
  · intros
    rename_i h _ _ ha i _ _ he hb
    rw [lift_exp,if_pos h,ha] at he
    exact (i _ _ ha hb).trans (Aux.M8PartA.step_value he)
  · intros
    rename_i h i _ _ he hb
    rw [lift_exp,if_neg h] at he
    exact i _ _ he hb
  · intros
    rename_i ha i _ _ he hb
    simp only [lower_exp,ha,Prod.mk.injEq] at he
    rw [← he.2]
    exact i _ _ ha (tree_names_bounded_Lift.mp hb).2
  · intros
    rename_i ha i j _ _ he hb
    simp +zetaDelta only [dite_eq_ite] at ha
    simp only [lower_exp,ha,Prod.mk.injEq] at he
    rw [← he.2]
    have hb := (tree_names_bounded_Lift.mp hb).2.1
    split at ha
    · exact i _ _ ha hb
    · exact j _ _ ha hb
  · intros
    rename_i h _ _ ha _ _ _ _ hb i j _ _ he hc
    simp +zetaDelta only [List.map_subtype,List.unattach_attach] at ha hb i j
    simp only [lower_exp,if_pos h,ha,hb] at he
    obtain ⟨hn,hc,hs⟩ := tree_names_bounded_Lift.mp hc
    refine (Aux.M8PartA.step_names ?_ ha (i _ _ hb hs) ?_).trans (j _ _ he hc)
    · rw [Aux.PartB_EVERY_iff]
      intro x hx
      obtain ⟨⟨f,y,e⟩,hm,rfl⟩ := List.mem_map.mp hx
      apply hn
      change exp_names _ _
      rw [exp_names]
      have mem : ∀ fs : Funs, (f,y,e) ∈ fs → exp_names_funs fs f := by
        intro fs
        induction fs with
        | nil => simp
        | cons p fs ih =>
          rcases p with ⟨g,z,d⟩
          intro h
          rw [exp_names_funs]
          rcases List.mem_cons.mp h with h|h
          · cases h
            exact .inl rfl
          · exact .inr (.inr (.inr (ih h)))
      exact .inl (mem _ hm)
    · intro x hx
      have hp := lift_funs_names_prefix hb
      change List.map Prod.fst _ = _ at hp
      rw [hp] at hx
      exact Aux.M8PartA.zip_names _ _ (List.mem_of_mem_take hx)
  · intros
    rename_i h _ _ _ _ ha _ _ hb i j _ _ he hc
    simp +zetaDelta only [List.map_subtype,List.unattach_attach] at ha hb i j
    simp only [lower_exp,if_neg h,ha,hb,Prod.mk.injEq] at he
    rw [← he.2]
    obtain ⟨_,hc,hs⟩ := tree_names_bounded_Lift.mp hc
    exact (i _ _ ha hs).trans (j _ _ hb hc)
  · intros
    rename_i he _
    rw [lower_exp] at he
    cases he
    exact Aux.M8PartA.Step.refl
  · intros
    rename_i ha i _ _ he hc
    simp only [dite_eq_ite] at ha i
    simp only [lower_exp,ha,Prod.mk.injEq] at he
    rw [← he.2]
    exact i _ _ ha (tree_names_bounded_Lift.mp hc).2
  · intros
    rename_i ha _ _ hb i j _ _ he hc
    simp only [lower_exp,ha,hb,Prod.mk.injEq] at he
    rw [← he.2]
    obtain ⟨_,h1,h2,_⟩ := tree_names_bounded_Lift.mp hc
    exact (i _ _ ha h1).trans (j _ _ hb h2)
  · intros
    rename_i ha _ _ hb _ _ hc i j k _ _ he hd
    simp only [lower_exp,ha,hb,hc,Prod.mk.injEq] at he
    rw [← he.2]
    obtain ⟨_,h1,h2,h3,_⟩ := tree_names_bounded_Lift.mp hd
    exact (i _ _ ha h1).trans ((j _ _ hb h2).trans (k _ _ hc h3))
  · intros
    rename_i h _ _ ha _ _ hb i j _ _ he hc
    simp only [lower_exp,if_pos h,ha,hb] at he
    obtain ⟨hn,h1,h2,_⟩ := tree_names_bounded_Lift.mp hc
    exact (i _ _ ha h1).trans ((Aux.M8PartA.step_name (hn _ (by change exp_names _ _; rw [exp_names]; exact .inl rfl)) hb).trans (j _ _ he h2))
  · intros
    rename_i h _ _ ha _ _ hb i j _ _ he hc
    simp only [lower_exp,if_neg h,ha,hb,Prod.mk.injEq] at he
    rw [← he.2]
    obtain ⟨_,h1,h2,_⟩ := tree_names_bounded_Lift.mp hc
    exact (i _ _ ha h1).trans (j _ _ hb h2)
  · intros
    rename_i ha _ _ hb i j _ _ he hc
    simp only [lower_exp,ha,hb,Prod.mk.injEq] at he
    rw [← he.2]
    obtain ⟨_,h1,h2,_⟩ := tree_names_bounded_Lift.mp hc
    exact (i _ _ ha h1).trans (j _ _ hb h2)
  · intros
    rename_i ha i _ _ he hc
    simp only [lower_exp,ha,Prod.mk.injEq] at he
    rw [← he.2]
    exact i _ _ ha (tree_names_bounded_Lift.mp hc).2.1
  · intros
    rename_i i _ _ he hc
    rw [lower_exp] at he
    exact i _ _ he (tree_names_bounded_Lift.mp hc).2.1
  · intros
    rename_i ha _ _ hb i j _ _ he hc
    simp only [lower_exp,ha,hb,Prod.mk.injEq] at he
    rw [← he.2]
    obtain ⟨_,h1,h2⟩ := tree_names_bounded_Lift.mp hc
    exact (i _ _ ha h1).trans (j _ _ hb h2)
  · intros
    rename_i ha _ _ hb i j _ _ he hc
    simp only [lower_exp,ha,hb,Prod.mk.injEq] at he
    rw [← he.2]
    obtain ⟨_,h1,h2⟩ := tree_names_bounded_Lift.mp hc
    exact (i _ _ ha h1).trans (j _ _ hb h2)
  · intros
    rename_i he _
    rw [lower_exp] at he
    · cases he
      exact Aux.M8PartA.Step.refl
    all_goals assumption
  · intros
    rename_i ha _ _ hb i j _ _ he hc
    simp +zetaDelta only at ha
    simp only [lift_pes,ha,hb,Prod.mk.injEq] at he
    rw [← he.2]
    exact (i _ _ ha hc.1).trans (j _ _ hb hc.2)
  · intros
    rename_i he _
    rw [lift_pes] at he
    · cases he
      exact Aux.M8PartA.Step.refl
    all_goals assumption
  · intros
    rename_i ha _ _ hb i j k _ _ he hc
    simp +zetaDelta only [dite_eq_ite] at ha
    simp only [lift_funs,ha,hb,Prod.mk.injEq] at he
    rw [← he.2]
    refine Aux.M8PartA.Step.trans ?_ (k _ _ hb hc.2)
    split at ha
    · exact i _ _ ha hc.1
    · exact j _ _ ha hc.1
  · intros
    rename_i he _
    rw [lift_funs] at he
    · cases he
      exact Aux.M8PartA.Step.refl
    all_goals assumption
  · intros
    rename_i he _
    rw [lift_exps] at he
    cases he
    exact Aux.M8PartA.Step.refl
  · intros
    rename_i ha _ _ hb i j _ _ he hc
    simp only [lift_exps,ha,hb,Prod.mk.injEq] at he
    rw [← he.2]
    exact (i _ _ ha hc.1).trans (j _ _ hb hc.2)

/- HOL4: lift_global_decs ds initial final ∧ lift_decs_avoid names ds ∧
  (∀name. id = Short name ⇒ name ∈ names) ⇒
  nsLookup final.v id = nsLookup initial.v id -/
theorem lift_global_decs_avoid_lookup : lift_global_decs ds initial final ∧ lift_decs_avoid names ds ∧
  (∀ name, i = Short name → name ∈ names) →
  nsLookup final.v i = nsLookup initial.v i := by
  rintro ⟨hg,ha,hn⟩
  induction hg with
  | nil => rfl
  | @valDecl s n e a ds t hv hc hs ih =>
    have ht : lift_decs_avoid names ds :=
      ⟨fun l x d h => ha.1 _ _ _ (List.mem_cons_of_mem _ h),
       fun l fs x h => ha.2 _ _ _ ⟨List.mem_cons_of_mem _ h.1,h.2⟩⟩
    have hne : i ≠ Short n := fun he => ha.1 _ _ _ List.mem_cons_self (hn _ he)
    rw [ih ht]
    simp [namespaceProps.Aux.nsLookup_nsBind_eq,hne]
  | @recDecl s fs ds t hd hc hs ih =>
    have ht : lift_decs_avoid names ds :=
      ⟨fun l x d h => ha.1 _ _ _ (List.mem_cons_of_mem _ h),
       fun l gs x h => ha.2 _ _ _ ⟨List.mem_cons_of_mem _ h.1,h.2⟩⟩
    rw [ih ht]
    simp only [nsLookup_build_rec_env]
    cases i with
    | Long => rfl
    | Short x =>
      have hne : ¬ MEM x (MAP Prod.fst fs) := fun he =>
        ha.2 _ _ _ ⟨List.mem_cons_self,he⟩ (hn _ rfl)
      simp [hne]

/- HOL4: lift_global_decs ds initial final ∧ lift_decs_avoid names ds ∧
  (∀name. id = Short name ⇒ name ∈ names ∨ IS_SOME (ALOOKUP locals name)) ⇒
  [HOL4 proof text removed]
    nsLookup (nsBindList locals initial.v) id -/
theorem lift_global_decs_avoid_locals_lookup : lift_global_decs ds initial final ∧ lift_decs_avoid names ds ∧
  (∀ name, i = Short name → name ∈ names ∨ IS_SOME (ALOOKUP locals name)) →
  nsLookup (nsBindList locals final.v) i =
    nsLookup (nsBindList locals initial.v) i := by
  rintro ⟨hg,ha,hn⟩
  cases i with
  | Long m i =>
    rw [namespaceProps.nsBindList_long_lookup,namespaceProps.nsBindList_long_lookup]
    exact lift_global_decs_avoid_lookup ⟨hg,ha,by simp⟩
  | Short x =>
    rw [namespaceProps.nsBindList_short_lookup,namespaceProps.nsBindList_short_lookup]
    cases he : ALOOKUP locals x with
    | some => rfl
    | none =>
      have hx := hn x rfl
      simp [he,IS_SOME] at hx
      exact lift_global_decs_avoid_lookup ⟨hg,ha,by intro y hy; cases hy; exact hx⟩

/- HOL4: lift_global_decs ds initial final ∧ lift_decs_avoid names ds ∧
  lift_env_rel R captures ren source (initial with v := nsBindList locals initial.v) ∧
  (∀x name. x ∈ FDOM captures ∧
    rename_var ren (Short x) = (Short name:(mlstring,mlstring) id) ⇒
    [HOL4 proof text removed]
  lift_env_rel R captures ren source (final with v := nsBindList locals final.v) -/
theorem lift_global_decs_avoid_env_rel : lift_global_decs ds initial final ∧ lift_decs_avoid names ds ∧
  lift_env_rel R captures ren source {initial with v := nsBindList locals initial.v} ∧
  (∀ x name, FDOM captures x ∧ rename_var ren (Short x) = Short name →
    names name ∨ IS_SOME (ALOOKUP locals name)) →
  lift_env_rel R captures ren source {final with v := nsBindList locals final.v} := by
  rintro ⟨hg,ha,⟨hc,hl,hs⟩,hn⟩
  have same : ∀ ds s t, lift_global_decs ds s t → s.c = t.c := by
    intro ds s t h
    induction h with
    | nil => rfl
    | valDecl _ _ _ ih => exact ih
    | recDecl _ _ _ ih => exact ih
  refine ⟨hc.trans (same ds initial final hg),?_,?_⟩
  · intro m i
    simp only
    rw [lift_global_decs_avoid_locals_lookup (names := names) (i := Long m i) ⟨hg,ha,by simp⟩]
    exact hl _ _
  · intro x hx
    simp only
    rw [lift_global_decs_avoid_locals_lookup (names := names) (i := rename_var ren (Short x))
      ⟨hg,ha,fun z hz => hn _ _ ⟨hx,hz⟩⟩]
    exact hs _ hx

/- HOL4: lift_pure_value env e v ∧ lift_pure_value env e w ⇒ v = w -/
theorem lift_pure_value_deterministic (env : EnvV) (e : exp) (a b : v) :
  lift_pure_value env e a ∧ lift_pure_value env e b → a = b := by
  rintro ⟨ha,hb⟩
  obtain ⟨hl,hf,hi,hc,ht,hn⟩ := lift_pure_value_cases_l
  apply ha (fun e a => ∀ b, lift_pure_value env e b → a = b) _ _ _ _ _ _ b hb
  · exact fun l b h => ((hl _ _ _).mp h).symm
  · exact fun x e b h => ((hf _ _ _ _).mp h).symm
  · intro i a h b h'
    exact Option.some.inj (h.symm.trans ((hi _ _ _).mp h'))
  · rintro c es xs a ⟨hr,hc1,hx⟩ b h
    obtain ⟨ys,hs,hc2,hy⟩ := (hc _ _ _ _).mp h
    have unique : ∀ (es : List exp) (xs ys : List v),
        LIST_REL (fun e a => ∀ b, lift_pure_value env e b → a = b) es xs →
        LIST_REL (lift_pure_value env) es ys → xs = ys := by
      intro es
      induction es with
      | nil => intro xs ys h k; cases xs <;> cases ys <;> simp_all only [LIST_REL]
      | cons e es ih =>
        rintro (_|⟨x,xs⟩) (_|⟨y,ys⟩) hx hy
        · rfl
        · cases hx
        · cases hy
        · rw [hx.1 _ hy.1,ih _ _ hx.2 hy.2]
    have eq := unique es xs ys hr hs
    subst ys
    exact Option.some.inj (hx.symm.trans hy)
  · intro x u ty ih b h
    exact ih b ((ht _ _ _ _).mp h)
  · intro x u l ih b h
    exact ih b ((hn _ _ _ _).mp h)

/- HOL4: ∀ds initial final. lift_global_decs ds initial final ⇒
  ∀other. lift_global_decs ds initial other ⇒ final = other -/
theorem lift_global_decs_deterministic : ∀ ds initial final, lift_global_decs ds initial final →
  ∀ other, lift_global_decs ds initial other → final = other := by
  intro ds s t h
  induction h with
  | nil => intro u hu; cases hu; rfl
  | valDecl hv hc hs ih =>
    intro u hu
    cases hu with
    | valDecl hv' hc' hs' =>
      cases lift_pure_value_deterministic _ _ _ _ ⟨hv,hv'⟩
      exact ih _ hs'
  | recDecl hd hc hs ih =>
    intro u hu
    cases hu with
    | recDecl _ _ hs' => exact ih _ hs'

/- HOL4: lift_state_decs_avoid (n,ds,used) (n1,ds1,used1) ∧
  lift_global_decs (REVERSE ds) base initial ∧
  lift_global_decs (REVERSE ds1) base final ⇒
  ∃extra. ds1 = extra ++ ds ∧
    lift_global_decs (REVERSE extra) initial final ∧
    lift_decs_avoid (FDOM used) extra -/
theorem lift_global_decs_state_suffix : lift_state_decs_avoid (n,ds,used) (n1,ds1,used1) ∧
  lift_global_decs (REVERSE ds) base initial ∧
  lift_global_decs (REVERSE ds1) base final →
  ∃ extra, ds1 = extra ++ ds ∧
    lift_global_decs (REVERSE extra) initial final ∧
    lift_decs_avoid (FDOM used) extra := by
  rintro ⟨⟨extra,h,hd⟩,hi,hf⟩
  change ds1 = extra ++ ds at h
  subst ds1
  simp only [REVERSE,List.reverse_append] at hf
  obtain ⟨mid,hm,ht⟩ := (lift_global_decs_append_iff _ _ _ _).mp hf
  cases lift_global_decs_deterministic _ _ _ hi _ hm
  exact ⟨extra,rfl,ht,hd⟩

/- HOL4: lift_state_decs_avoid (n,ds,used) (n1,ds1,used1) ∧
  lift_global_decs (REVERSE ds) base initial ∧
  lift_global_decs (REVERSE ds1) base final ∧
  lift_env_rel R captures ren source (initial with v := nsBindList locals initial.v) ∧
  (∀x name. x ∈ FDOM captures ∧
    rename_var ren (Short x) = (Short name:(mlstring,mlstring) id) ⇒
    name ∈ FDOM used ∨ IS_SOME (ALOOKUP locals name)) ⇒
  lift_env_rel R captures ren source (final with v := nsBindList locals final.v) -/
theorem lift_state_decs_avoid_env_rel : lift_state_decs_avoid (n,ds,used) (n1,ds1,used1) ∧
  lift_global_decs (REVERSE ds) base initial ∧ lift_global_decs (REVERSE ds1) base final ∧
  lift_env_rel R captures ren source {initial with v := nsBindList locals initial.v} ∧
  (∀ x name, FDOM captures x ∧ rename_var ren (Short x) = Short name →
    FDOM used name ∨ IS_SOME (ALOOKUP locals name)) →
  lift_env_rel R captures ren source {final with v := nsBindList locals final.v} := by
  rintro ⟨ha,hg,ht,hr⟩
  obtain ⟨extra,_,he,hd⟩ := lift_global_decs_state_suffix ⟨ha,hg,ht⟩
  have rev : lift_decs_avoid (FDOM used) (REVERSE extra) := by
    simpa [lift_decs_avoid,REVERSE] using hd
  exact lift_global_decs_avoid_env_rel ⟨he,rev,hr⟩

/- HOL4: lift_state_decs_avoid (n,ds,used) (n1,ds1,used1) ∧
  lift_global_decs (REVERSE ds) base initial ∧
  lift_global_decs (REVERSE ds1) base final ∧
  (∀name. id = Short name ⇒ name ∈ FDOM used ∨ IS_SOME (ALOOKUP locals name)) ⇒
  [HOL4 proof text removed]
    nsLookup (nsBindList locals initial.v) id -/
theorem lift_state_decs_avoid_lookup : lift_state_decs_avoid (n,ds,used) (n1,ds1,used1) ∧
  lift_global_decs (REVERSE ds) base initial ∧
  lift_global_decs (REVERSE ds1) base final ∧
  (∀ name, i = Short name → name ∈ FDOM used ∨ IS_SOME (ALOOKUP locals name)) →
  nsLookup (nsBindList locals final.v) i =
    nsLookup (nsBindList locals initial.v) i := by
  rintro ⟨ha,hg,ht,hr⟩
  obtain ⟨extra,_,he,hd⟩ := lift_global_decs_state_suffix ⟨ha,hg,ht⟩
  have rev : lift_decs_avoid (FDOM used) (REVERSE extra) := by
    simpa [lift_decs_avoid,REVERSE] using hd
  exact lift_global_decs_avoid_locals_lookup ⟨he,rev,hr⟩

/- HOL4: lift_function_body bound ren st x tree = (body,st1) ∧
  tree_names_bounded limit tree ∧ limit ≤ FST st ∧ lift_state_fresh st ⇒
  lift_state_fresh st1 ∧ lift_state_decs_avoid st st1 -/
theorem lift_function_body_fresh : lift_function_body bound ren st x tree = (body,st1) ∧
  tree_names_bounded limit tree ∧ limit ≤ Prod.fst st ∧ lift_state_fresh st →
  lift_state_fresh st1 ∧ lift_state_decs_avoid st st1 := by
  rintro ⟨h,ht⟩
  unfold lift_function_body at h
  split at h
  · exact (lift_exp_fresh (limit := limit)).2.1 _ _ _ _ _ _ _ ⟨h,ht⟩
  · exact (lift_exp_fresh (limit := limit)).1 _ _ _ _ _ _ _ ⟨h,ht⟩

/- HOL4: lift_renamed_names (fdomsub ren x) names DELETE x ⊆
    lift_renamed_names ren (names DELETE x) -/
theorem lift_renamed_names_shadow : SUBSET (DIFF (lift_renamed_names (fdomsub ren x) names) (INSERT x EMPTY))
  (lift_renamed_names ren (DIFF names (INSERT x EMPTY))) := by
  rintro y ⟨⟨z,hz,hr⟩,hn⟩
  by_cases h : x = z
  · subst z
    rw [rename_var_shadow] at hr
    cases hr
    exact False.elim (hn (Or.inl rfl))
  · rw [rename_var_shadow_other h] at hr
    exact ⟨z,⟨hz,by simp [INSERT,EMPTY,Ne.symm h]⟩,hr⟩

/- HOL4: (∀mode e st1. lower_exp mode bound ren st tree = (e,st1) ⇒
    exp_free_names e ⊆ names ∪ FDOM (SND (SND st1))) ⇒
  ∀mode e st1. lift_exp mode bound ren st tree = (e,st1) ⇒
    exp_free_names e ⊆ names ∪ FDOM (SND (SND st1)) -/
theorem lift_exp_free_names_from_lower :
  (∀ mode e st1, lower_exp mode bound ren st tree = (e,st1) →
    SUBSET (exp_free_names e) (UNION names (FDOM (Prod.snd (Prod.snd st1))))) →
  ∀ mode e st1, lift_exp mode bound ren st tree = (e,st1) →
    SUBSET (exp_free_names e) (UNION names (FDOM (Prod.snd (Prod.snd st1)))) := by
  intro h m e t ht
  rcases tree with ⟨a,f,v,cs⟩
  rw [lift_exp] at ht
  split at ht
  · generalize he : lower_exp _ _ _ _ _ = z at ht
    rcases z with ⟨d,n,ds,u⟩
    cases ht
    intro x hx
    right
    simp [exp_free_names,INSERT,EMPTY] at hx
    subst x
    simp [FUPDATE,FDOM]
  · exact h _ _ _ ht

/- HOL4: (∀mode e st1. lower_exp mode bound ren st tree = (e,st1) ⇒
    exp_free_names e ⊆ names ∪ FDOM (SND (SND st1))) ⇔
  (∀mode e st1.
    lower_exp mode bound ren st tree = (e,st1) ∨
    lift_exp mode bound ren st tree = (e,st1) ⇒
    exp_free_names e ⊆ names ∪ FDOM (SND (SND st1))) -/
theorem lift_exp_free_names_lower_iff :
  ((∀ mode e st1, lower_exp mode bound ren st tree = (e,st1) →
    SUBSET (exp_free_names e) (UNION names (FDOM (Prod.snd (Prod.snd st1))))) ↔
   (∀ mode e st1, (lower_exp mode bound ren st tree = (e,st1) ∨ lift_exp mode bound ren st tree = (e,st1)) →
    SUBSET (exp_free_names e) (UNION names (FDOM (Prod.snd (Prod.snd st1)))))) := by
  exact ⟨fun h m e s he => he.elim (h m e s)
    (lift_exp_free_names_from_lower h m e s),fun h m e s he => h m e s (Or.inl he)⟩

/- HOL4: lift_state_extends st st1 ⇒
  FDOM (SND (SND st)) ⊆ FDOM (SND (SND st1)) -/
theorem lift_state_extends_used : lift_state_extends st st1 →
  SUBSET (FDOM (Prod.snd (Prod.snd st))) (FDOM (Prod.snd (Prod.snd st1))) := by
  exact fun h => h.2.1

/- HOL4: rename_var (delete_all names ren) (Short x) =
    if MEM x names then (Short x:(mlstring,mlstring) id)
    else rename_var ren (Short x) -/
theorem rename_var_delete_all : rename_var (delete_all names ren) (Short x) =
    if MEM x names then (Short x: IdN)
    else rename_var ren (Short x) := by
  simp only [rename_var, delete_all_lookup]
  split <;> rfl

/- HOL4: (∀original mapped. FLOOKUP ren original = SOME mapped ∧ mapped ≠ original ⇒
     ¬MEM mapped names) ∧
  rename_var (delete_all names ren) (Short name) = (Short renamed:(mlstring,mlstring) id) ⇒
  (MEM name names ⇔ MEM renamed names) -/
theorem rename_var_delete_all_mem : (∀ original mapped, FLOOKUP ren original = some mapped ∧ mapped ≠ original →
     ¬MEM mapped names) ∧
  rename_var (delete_all names ren) (Short name) = (Short renamed: IdN) →
  (MEM name names ↔ MEM renamed names) := by
  rintro ⟨h,hr⟩
  rw [rename_var_delete_all] at hr
  split at hr
  · cases hr
    exact Iff.rfl
  · rename_i hn
    simp only [rename_var] at hr
    cases he : FLOOKUP ren name <;> rw [he] at hr <;> cases hr
    · exact Iff.rfl
    · rename_i a
      by_cases ha : a = name
      · subst a
        exact Iff.rfl
      · exact iff_of_false hn (h _ _ ⟨he,ha⟩)

/- HOL4: choose_name bound x st = (y,st1) ⇒ y ∈ FDOM (SND (SND st1)) -/
theorem choose_name_used : choose_name bound x st = (y,st1) → y ∈ FDOM (Prod.snd (Prod.snd st1)) := by
  rcases st with ⟨n,ds,u⟩
  simp only [choose_name]
  split <;> intro h <;> cases h <;> change FDOM _ _ <;> simp [FDOM,FUPDATE]

/- HOL4: lift_renaming_wf ren used ∧ lift_state_fresh (n,ds,used) ∧
  bump x 0 ≤ n ∧ choose_name bound x (n,ds,used) = (y,n1,ds1,used1) ⇒
  lift_renaming_wf (ren |+ (x,y)) used1 -/
theorem choose_name_renaming_wf : lift_renaming_wf ren used ∧ lift_state_fresh (n,ds,used) ∧
  bump x 0 ≤ n ∧ choose_name bound x (n,ds,used) = (y,n1,ds1,used1) →
  lift_renaming_wf (FUPDATE ren (x,y)) used1 := by
  rintro ⟨⟨hdom,hinj⟩,hs,hx,hc⟩
  obtain ⟨_,_,hy,hu,_⟩ := choose_name_fresh ⟨hx,hs,hc⟩
  have ne : ∀ a, FLOOKUP ren a ≠ some y := by
    intro a ha
    have hd := hdom _ _ ha
    change (FLOOKUP used y).isSome at hd
    simp [hy] at hd
  subst used1
  constructor
  · intro a z h
    by_cases ha : a = x
    · subst a
      simp [FLOOKUP,FUPDATE] at h
      subst z
      simp [FUPDATE,FDOM]
    · have he : FLOOKUP ren a = some z := by simpa [FLOOKUP,FUPDATE,ha] using h
      exact Aux.M8PartA.update_domain _ _ _ z
        (Aux.M8PartA.update_domain _ _ _ z (hdom _ _ he))
  · rintro a b z ⟨ha,hb⟩
    by_cases ea : a = x <;> by_cases eb : b = x <;>
      simp only [FLOOKUP,FUPDATE,ea,eb,if_true,if_false,Option.some.injEq] at ha hb
    · exact ea.trans eb.symm
    · subst z
      exact False.elim (ne b hb)
    · subst z
      exact False.elim (ne a ha)
    · exact hinj _ _ _ ⟨ha,hb⟩

/- HOL4: SND (SND (emit_dec d st)) = SND (SND st) -/
theorem emit_dec_used : Prod.snd (Prod.snd (emit_dec d st)) = Prod.snd (Prod.snd st) := by rfl

/- HOL4: ∀xs bound (st:num # dec list # (mlstring |-> unit)) ys st1.
    choose_names bound xs st = (ys,st1) ⇒
    LENGTH ys = LENGTH xs ∧ set ys ⊆ FDOM (SND (SND st1)) -/
theorem choose_names_used : ∀ (xs : List varN) (bound : Names) (st st1 : St) (ys : List varN),
  choose_names bound xs st = (ys,st1) → LENGTH ys = LENGTH xs ∧
  SUBSET (LIST_TO_SET ys) (FDOM (Prod.snd (Prod.snd st1))) := by
  intro xs
  induction xs with
  | nil =>
    intro b st st1 ys h
    cases h
    exact ⟨rfl,by intro a ha; cases ha⟩
  | cons x xs ih =>
    intro b st st1 ys h
    cases hy : choose_name b x st with
    | mk y t =>
      cases hz : choose_names b xs t with
      | mk zs u =>
        simp only [choose_names,hy,hz,Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        obtain ⟨hl,hd⟩ := ih _ _ _ _ hz
        refine ⟨congrArg Nat.succ hl,?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact (choose_names_extends _ _ _ _ _ hz).2.1 _ (choose_name_used hy)
        · exact hd _ ha

/- HOL4: ∀xs bound n ds used ys n1 ds1 used1 ren.
    lift_renaming_wf ren used ∧ lift_state_fresh (n,ds,used) ∧
    EVERY (λx. bump x 0 ≤ n) xs ∧
    choose_names bound xs (n,ds,used) = (ys,n1,ds1,used1) ⇒
    lift_renaming_wf (ren |++ ZIP (xs,ys)) used1 -/
theorem choose_names_renaming_wf : ∀ xs bound n ds used ys n1 ds1 used1 ren,
  lift_renaming_wf ren used ∧ lift_state_fresh (n,ds,used) ∧
  EVERY (fun x => bump x 0 ≤ n) xs ∧ choose_names bound xs (n,ds,used) = (ys,n1,ds1,used1) →
  lift_renaming_wf (FUPDATE_LIST ren (ZIP (xs,ys))) used1 := by
  intro xs
  induction xs with
  | nil =>
    rintro b n ds u ys m es v r ⟨hw,_,_,h⟩
    cases h
    simpa [ZIP,FUPDATE_LIST] using hw
  | cons x xs ih =>
    rintro b n ds u ys l gs q r ⟨hw,hf,ha,h⟩
    obtain ⟨y,m,es,v,hy⟩ : ∃ y m es v, choose_name b x (n,ds,u) = (y,m,es,v) := ⟨_,_,_,_,rfl⟩
    obtain ⟨zs,k,fs,w,hz⟩ : ∃ zs k fs w, choose_names b xs (m,es,v) = (zs,k,fs,w) := ⟨_,_,_,_,rfl⟩
    simp only [choose_names,hy,hz] at h
    cases h
    obtain ⟨hle,hds,huy,hv,hfr⟩ := choose_name_fresh ⟨ha.1,hf,hy⟩
    have tail : EVERY (fun a => bump a 0 ≤ m) xs := by
      have mono : ∀ xs, EVERY (fun a => bump a 0 ≤ n) xs → EVERY (fun a => bump a 0 ≤ m) xs := by
        intro ls
        induction ls with
        | nil => intro; trivial
        | cons a ls hi => exact fun hn => ⟨Nat.le_trans hn.1 hle,hi hn.2⟩
      exact mono xs ha.2
    have hh := choose_name_renaming_wf ⟨hw,hf,ha.1,hy⟩
    simp only [ZIP,FUPDATE_LIST,List.foldl_cons]
    exact ih _ _ _ _ _ _ _ _ _ ⟨hh,hfr,tail,hz⟩

/- HOL4: ∀bindings ren x y.
    rename_var (ren |++ bindings) (Short x) = (Short y:(mlstring,mlstring) id) ⇒
    (¬MEM x (MAP FST bindings) ∧ rename_var ren (Short x) = (Short y:(mlstring,mlstring) id)) ∨
    MEM y (MAP SND bindings) -/
theorem rename_var_updates : ∀ bindings ren x y,
    rename_var (FUPDATE_LIST ren bindings) (Short x) = (Short y: IdN) →
    (¬MEM x (MAP Prod.fst bindings) ∧ rename_var ren (Short x) = (Short y: IdN)) ∨
    MEM y (MAP Prod.snd bindings) := by
  intro bindings
  induction bindings with
  | nil => exact fun _ _ _ h => Or.inl ⟨by simp,h⟩
  | cons b bs ih =>
    rcases b with ⟨a,z⟩
    intro r u v h
    simp only [MAP,List.map_cons,MEM,List.mem_cons]
    rcases ih (FUPDATE r (a,z)) u v h with ⟨hn,he⟩ | hm
    · by_cases hu : a = u
      · subst a
        rw [rename_var_bind] at he
        cases he
        exact Or.inr (Or.inl rfl)
      · rw [rename_var_bind_other hu] at he
        exact Or.inl ⟨not_or.mpr ⟨Ne.symm hu,hn⟩,he⟩
    · exact Or.inr (Or.inr hm)

/- HOL4: ∀bindings ren x.
    ¬MEM x (MAP FST bindings) ⇒
    rename_var (ren |++ bindings) (Short x) =
      (rename_var ren (Short x):(mlstring,mlstring) id) -/
theorem rename_var_updates_other : ∀ bindings ren x,
    ¬MEM x (MAP Prod.fst bindings) →
    rename_var (FUPDATE_LIST ren bindings) (Short x) =
      (rename_var ren (Short x): IdN) := by
  intro bindings
  induction bindings with
  | nil => intros; rfl
  | cons b bs ih =>
    rcases b with ⟨a,y⟩
    intro r z h
    simp only [MAP,List.map_cons,MEM,List.mem_cons,not_or] at h
    exact (ih (FUPDATE r (a,y)) z h.2).trans (rename_var_bind_other (Ne.symm h.1))

theorem _root_.Aux.M8PartA.zip_both {α β : Type} (xs : List α) (ys : List β) (h : LENGTH ys = LENGTH xs) :
    (ZIP (xs,ys)).map Prod.fst = xs ∧ (ZIP (xs,ys)).map Prod.snd = ys := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => simp [ZIP]
    | cons => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      have := ih ys (by simpa using h)
      simp [ZIP,this.1,this.2]

theorem _root_.Aux.M8PartA.rel_right {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : LIST_REL R xs ys) {y : β} (hy : y ∈ ys) : ∃ x, x ∈ xs ∧ R x y := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => cases hy
    | cons => cases h
  | cons a xs ih =>
    cases ys with
    | nil => cases hy
    | cons b ys =>
      rcases List.mem_cons.mp hy with rfl|hy
      · exact ⟨a,List.mem_cons_self,h.1⟩
      · obtain ⟨x,hx,hr⟩ := ih h.2 hy
        exact ⟨x,List.mem_cons_of_mem _ hx,hr⟩

theorem _root_.Aux.M8PartA.rename_cases {ren : Ren} {used : Names} {original mapped : varN} (h : lift_renaming_wf ren used ∧
    rename_var ren (Short original) = (Short mapped: IdN)) : original = mapped ∨ FDOM used mapped := by
  obtain ⟨hw,h⟩ := h
  simp only [rename_var] at h
  cases he : FLOOKUP ren original <;> rw [he] at h <;> cases h
  · exact Or.inl rfl
  · exact Or.inr (hw.1 _ _ he)

/- HOL4: EVERY (λname. bump name 0 ≤ n) names ∧ lift_state_fresh (n,ds,used) ∧
  choose_names bound names (n,ds,used) = (names',n1,ds1,used1) ∧
  lift_renaming_wf ren used ∧
  (∀name. name ∈ captures ⇒ bump name 0 ≤ n) ⇒
  ∀name mapped.
    name ∈ captures ∧
    rename_var (ren |++ ZIP (names,names')) (Short name) =
      [HOL4 proof text removed]
    (MEM name names ⇔ MEM mapped names') -/
theorem choose_names_capture_membership (captures : set varN) :
  EVERY (fun name => bump name 0 ≤ n) names ∧ lift_state_fresh (n,ds,used) ∧
  choose_names bound names (n,ds,used) = (names',n1,ds1,used1) ∧ lift_renaming_wf ren used ∧
  (∀ name, captures name → bump name 0 ≤ n) →
  ∀ name mapped, captures name ∧ rename_var (FUPDATE_LIST ren (ZIP (names,names'))) (Short name) = Short mapped →
    (MEM name names ↔ MEM mapped names') := by
  rintro ⟨hb,hf,hc,hw,hcap⟩ x y ⟨hx,hr⟩
  obtain ⟨_,_,_,hl,_,_,hy,hs⟩ := choose_names_fresh _ _ _ _ _ _ _ _ _ ⟨hb,hf,hc⟩
  have hz : (ZIP (names,names')).map Prod.fst = names ∧ (ZIP (names,names')).map Prod.snd = names' :=
    Aux.M8PartA.zip_both _ _ hl
  constructor
  · intro hm
    rcases rename_var_updates _ _ _ _ hr with ⟨hn,_⟩|h
    · exact absurd (by rw [MAP,hz.1]; exact hm) hn
    · rwa [MAP,hz.2] at h
  · intro hm
    apply Classical.byContradiction
    intro hn
    rw [rename_var_updates_other _ _ _ (by rw [MAP,hz.1]; exact hn)] at hr
    rcases Aux.M8PartA.rename_cases ⟨hw,hr⟩ with rfl|hu
    · rcases Aux.M8PartA.rel_right hs hm with ⟨z,hz,⟨rfl,_⟩|⟨k,hk,rfl⟩⟩
      · exact hn hz
      · exact bump_make_name (Nat.le_trans (hcap _ hx) hk) rfl
    · have := hy y hm
      change (FLOOKUP used y).isSome at hu
      simp [this] at hu

/- HOL4: (∀t e tree n fvs.
    annotate_exp t e = (tree,n,fvs) ∧ source_dce$no_Open e ⇒
    ∀bound ren st mode result st1.
      lower_exp mode bound ren st tree = (result,st1) ∨
      lift_exp mode bound ren st tree = (result,st1) ⇒
      exp_free_names result ⊆
        lift_renamed_names ren (exp_free_names e) ∪ FDOM (SND (SND st1))) ∧
  (∀t es trees n fvs.
    annotate_exps t es = (trees,n,fvs) ∧ EVERY source_dce$no_Open es ⇒
    ∀mode bound ren st results st1.
      lift_exps mode bound ren st trees = (results,st1) ⇒
      exp_free_names_exps results ⊆
        lift_renamed_names ren (exp_free_names_exps es) ∪ FDOM (SND (SND st1))) ∧
  (∀t pes trees n fvs.
    annotate_pes t pes = (trees,n,fvs) ∧
    EVERY (λ(p,e). source_dce$no_Open e) pes ⇒
    ∀mode bound ren st results st1.
      lift_pes mode bound ren st (MAP FST pes) trees = (results,st1) ⇒
      exp_free_names_pes results ⊆
        lift_renamed_names ren (exp_free_names_pes pes) ∪ FDOM (SND (SND st1))) ∧
  (∀t funs trees n fvs.
    annotate_funs t funs = (trees,n,fvs) ∧
    EVERY (λ(f,x,e). source_dce$no_Open e) funs ⇒
    ∀bound ren st names results st1.
      LENGTH names = LENGTH funs ∧
      lift_funs bound ren st (ZIP (names,MAP (FST o SND) funs)) trees =
        (results,st1) ⇒
      exp_free_names_funs results ⊆
        lift_renamed_names ren (exp_free_names_funs funs) ∪ FDOM (SND (SND st1))) -/
theorem lift_annotated_free_names :
  (∀ t e tree n fvs, annotate_exp t e = (tree,n,fvs) ∧ source_dce.no_Open e →
    ∀ bound ren st mode result st1, (lower_exp mode bound ren st tree = (result,st1) ∨ lift_exp mode bound ren st tree = (result,st1)) →
      SUBSET (exp_free_names result) (UNION (lift_renamed_names ren (exp_free_names e)) (FDOM (Prod.snd (Prod.snd st1))))) ∧
  (∀ t es trees n fvs, annotate_exps t es = (trees,n,fvs) ∧ EVERY source_dce.no_Open es →
    ∀ mode bound ren st results st1, lift_exps mode bound ren st trees = (results,st1) →
      SUBSET (exp_free_names_exps results) (UNION (lift_renamed_names ren (exp_free_names_exps es)) (FDOM (Prod.snd (Prod.snd st1))))) ∧
  (∀ t pes trees n fvs, annotate_pes t pes = (trees,n,fvs) ∧ EVERY (fun p => source_dce.no_Open p.2) pes →
    ∀ mode bound ren st results st1, lift_pes mode bound ren st (pes.map Prod.fst) trees = (results,st1) →
      SUBSET (exp_free_names_pes results) (UNION (lift_renamed_names ren (exp_free_names_pes pes)) (FDOM (Prod.snd (Prod.snd st1))))) ∧
  (∀ t funs trees n fvs, annotate_funs t funs = (trees,n,fvs) ∧ EVERY (fun z => source_dce.no_Open z.2.2) funs →
    ∀ bound ren st names results st1, LENGTH names = LENGTH funs ∧
      lift_funs bound ren st (ZIP (names,funs.map fun z => z.2.1)) trees = (results,st1) →
      SUBSET (exp_free_names_funs results) (UNION (lift_renamed_names ren (exp_free_names_funs funs)) (FDOM (Prod.snd (Prod.snd st1))))) := by
  suffices h : ∀ t, (∀ e tree n fvs, annotate_exp t e = (tree,n,fvs) ∧ source_dce.no_Open e →
      ∀ bound ren st mode result st1, (lower_exp mode bound ren st tree = (result,st1) ∨ lift_exp mode bound ren st tree = (result,st1)) →
        SUBSET (exp_free_names result) (UNION (lift_renamed_names ren (exp_free_names e)) (FDOM (Prod.snd (Prod.snd st1))))) ∧
      (∀ pes trees n fvs, annotate_pes t pes = (trees,n,fvs) ∧ EVERY (fun p => source_dce.no_Open p.2) pes →
      ∀ mode bound ren st results st1, lift_pes mode bound ren st (pes.map Prod.fst) trees = (results,st1) →
        SUBSET (exp_free_names_pes results) (UNION (lift_renamed_names ren (exp_free_names_pes pes)) (FDOM (Prod.snd (Prod.snd st1))))) ∧
      (∀ funs trees n fvs, annotate_funs t funs = (trees,n,fvs) ∧ EVERY (fun z => source_dce.no_Open z.2.2) funs →
      ∀ bound ren st names results st1, LENGTH names = LENGTH funs ∧
        lift_funs bound ren st (ZIP (names,funs.map fun z => z.2.1)) trees = (results,st1) →
        SUBSET (exp_free_names_funs results) (UNION (lift_renamed_names ren (exp_free_names_funs funs)) (FDOM (Prod.snd (Prod.snd st1))))) ∧
      (∀ es trees n fvs, annotate_exps t es = (trees,n,fvs) ∧ EVERY source_dce.no_Open es →
      ∀ mode bound ren st results st1, lift_exps mode bound ren st trees = (results,st1) →
        SUBSET (exp_free_names_exps results) (UNION (lift_renamed_names ren (exp_free_names_exps es)) (FDOM (Prod.snd (Prod.snd st1))))) by
    exact ⟨fun t => (h t).1,fun t => (h t).2.2.2,fun t => (h t).2.1,fun t => (h t).2.2.1⟩
  have low : ∀ (tree : lift_tree) (e : exp),
      (∀ b r s m d s1, lower_exp m b r s tree = (d,s1) →
        SUBSET (exp_free_names d) (UNION (lift_renamed_names r (exp_free_names e)) (FDOM s1.2.2))) →
      ∀ b r s m d s1, (lower_exp m b r s tree = (d,s1) ∨ lift_exp m b r s tree = (d,s1)) →
        SUBSET (exp_free_names d) (UNION (lift_renamed_names r (exp_free_names e)) (FDOM s1.2.2)) :=
    fun _ _ h b r s => lift_exp_free_names_lower_iff.mp (h b r s)
  have mono : ∀ (r : Ren) (A B : set varN) z, (∀ y, A y → B y) → lift_renamed_names r A z → lift_renamed_names r B z :=
    fun _ _ _ _ h ⟨y,hy,hr⟩ => ⟨y,h y hy,hr⟩
  have all : ∀ (r : Ren) (ns : List varN) (A : set varN) z, z ∉ ns →
      lift_renamed_names (delete_all ns r) A z → lift_renamed_names r (DIFF A (LIST_TO_SET ns)) z := by
    rintro r ns A z hz ⟨y,hy,hr⟩
    rw [rename_var_delete_all] at hr
    split at hr
    · cases hr
      contradiction
    · rename_i hn
      exact ⟨y,⟨hy,hn⟩,hr⟩
  have one : ∀ (r : Ren) (x : varN) (A : set varN) z, z ≠ x →
      lift_renamed_names (fdomsub r x) A z → lift_renamed_names r (DELETE A x) z := by
    intro r x A z hz h
    obtain ⟨y,⟨hy,hn⟩,hr⟩ := all r [x] A z (by simpa using hz) h
    exact ⟨y,⟨hy,fun h => hn (by rw [h]; exact List.mem_cons_self)⟩,hr⟩
  have up : ∀ {m b r s a d u}, lift_exp m b r s a = (d,u) → ∀ z, FDOM s.2.2 z → FDOM u.2.2 z :=
    fun h => (lift_exp_state_extends.1 _ _ _ _ _ _ _ h).2.1
  have ups : ∀ {m b r s a d u}, lift_exps m b r s a = (d,u) → ∀ z, FDOM s.2.2 z → FDOM u.2.2 z :=
    fun h => (lift_exp_state_extends.2.2.1 _ _ _ _ _ _ _ h).2.1
  have upp : ∀ {m b r s a c d u}, lift_pes m b r s a c = (d,u) → ∀ z, FDOM s.2.2 z → FDOM u.2.2 z :=
    fun h => (lift_exp_state_extends.2.2.2.1 _ _ _ _ _ _ _ _ h).2.1
  have upf : ∀ {b r s a c d u}, lift_funs b r s a c = (d,u) → ∀ z, FDOM s.2.2 z → FDOM u.2.2 z :=
    fun h => (lift_exp_state_extends.2.2.2.2 _ _ _ _ _ _ _ h).2.1
  have body : ∀ (a : lift_tree) (e : exp),
      (∀ b r s m d s1, (lower_exp m b r s a = (d,s1) ∨ lift_exp m b r s a = (d,s1)) →
        SUBSET (exp_free_names d) (UNION (lift_renamed_names r (exp_free_names e)) (FDOM s1.2.2))) →
      ∀ b r s x d s1, lift_function_body b r s x a = (d,s1) → ∀ z, exp_free_names d z → z ≠ x →
        lift_renamed_names r (DELETE (exp_free_names e) x) z ∨ FDOM s1.2.2 z := by
    intro a e h b r s x d s1 hb z hz hne
    have hh : lift_renamed_names (fdomsub r x) (exp_free_names e) z ∨ FDOM s1.2.2 z := by
      unfold lift_function_body at hb
      split at hb
      · exact h _ _ _ _ _ _ (.inl hb) z hz
      · exact h _ _ _ _ _ _ (.inr hb) z hz
    exact hh.imp (one r x _ z hne) id
  intro t
  apply annotate_exp.mutual_induct t
  · rintro l _ _ _ ⟨he,ho⟩
    rw [annotate_exp] at he
    cases he
    apply low
    intro b r s m d s1 hl z hz
    rw [lower_exp] at hl
    · cases hl
      rw [exp_free_names] at hz
      cases hz
    all_goals simp
  · rintro c es a n u ha i _ _ _ ⟨he,ho⟩
    rw [annotate_exp, ha] at he
    cases he
    simp only [source_dce.no_Open,every_exp,source_dce.is_Open,not_false_eq_true,true_and] at ho
    apply low
    intro b r s m d s1 hl z hz
    obtain ⟨xs,t1,hx⟩ : ∃ xs t1, lift_exps m b r s a = (xs,t1) := ⟨_,_,rfl⟩
    simp only [lower_exp,hx,Prod.mk.injEq] at hl
    obtain ⟨rfl,rfl⟩ := hl
    rw [exp_free_names] at hz ⊢
    exact i _ _ _ ⟨ha,ho⟩ _ _ _ _ _ _ hx z hz
  · rintro f e a n u ha i _ _ _ ⟨he,ho⟩
    rw [annotate_exp, ha] at he
    cases he
    simp only [source_dce.no_Open,every_exp,source_dce.is_Open,not_false_eq_true,true_and] at ho
    apply low
    intro b r s m d s1 hl z hz
    rw [lower_function_body] at hl
    cases hl
    rw [exp_free_names] at hz ⊢
    exact body a e (i _ _ _ ⟨ha,ho⟩) _ _ _ _ _ _ rfl z hz.1 hz.2
  · rintro fs e a n u ha b' m' v hb i j _ _ _ ⟨he,ho⟩
    rw [annotate_exp, ha, hb] at he
    cases he
    simp only [source_dce.no_Open,every_exp,source_dce.is_Open,not_false_eq_true,true_and] at ho
    apply low
    intro b r s m d s1 hl z hz
    rw [exp_free_names]
    by_cases hc : m ≠ KeepValue ∧ maps_disjoint (delete_all (fs.map Prod.fst) u) b
    · obtain ⟨ys,t1,hy⟩ : ∃ ys t1, choose_names b (fs.map Prod.fst) s = (ys,t1) := ⟨_,_,rfl⟩
      obtain ⟨gs,t2,hg⟩ : ∃ gs t2, lift_funs (bind_all (fs.map Prod.fst) (delete_all (fs.map Prod.fst) b))
        (FUPDATE_LIST r (ZIP (fs.map Prod.fst,ys))) t1 (ZIP (ys,fs.map fun z => z.2.1)) a = (gs,t2) := ⟨_,_,rfl⟩
      simp only [lower_exp,if_pos hc,hy,hg] at hl
      obtain ⟨hlen,hu⟩ := choose_names_used _ _ _ _ _ hy
      obtain ⟨h1,h2⟩ := Aux.M8PartA.zip_both (fs.map Prod.fst) ys hlen
      rcases j _ _ _ ⟨hb,ho.1⟩ _ _ _ _ _ _ (.inr hl) z hz with ⟨y,hy',hr⟩|hd
      · rcases rename_var_updates _ _ _ _ hr with ⟨hn,hr'⟩|hs
        · rw [MAP,h1] at hn
          exact .inl ⟨y,⟨.inr hy',hn⟩,hr'⟩
        · rw [MAP,h2] at hs
          exact .inr (up hl z (upf hg z (hu z hs)))
      · exact .inr hd
    · obtain ⟨gs,t1,hg⟩ : ∃ gs t1, lift_funs (bind_all (fs.map Prod.fst) b) (delete_all (fs.map Prod.fst) r) s
        (fs.map fun z => (z.1,z.2.1)) a = (gs,t1) := ⟨_,_,rfl⟩
      obtain ⟨d',t2,hd⟩ : ∃ d' t2, lift_exp m (bind_all (fs.map Prod.fst) b) (delete_all (fs.map Prod.fst) r) t1 b' = (d',t2) := ⟨_,_,rfl⟩
      simp only [lower_exp,if_neg hc,hg,hd,Prod.mk.injEq] at hl
      obtain ⟨rfl,rfl⟩ := hl
      have names : gs.map Prod.fst = fs.map Prod.fst := by
        have hp := lift_funs_names_prefix hg
        rw [annotate_LENGTH.2.2 _ _ _ _ _ ha] at hp
        simpa [MAP,TAKE,List.map_map,Function.comp_def,List.take_of_length_le] using hp
      rw [exp_free_names,names] at hz
      obtain ⟨hz,hn⟩ := hz
      have hzip : (fs.map fun z => (z.1,z.2.1)) = ZIP (fs.map Prod.fst,fs.map fun z => z.2.1) := by
        clear hg ha i ho hn names hb hc hd
        induction fs with
        | nil => simp [ZIP]
        | cons p fs ih => simp only [List.map_cons,ZIP,ih]
      rw [hzip] at hg
      rcases hz with hz|hz
      · rcases i _ _ _ ⟨ha,ho.2⟩ _ _ _ _ _ _ ⟨by simp,hg⟩ z hz with h|h
        · exact .inl (mono _ _ _ _ (fun y h => ⟨.inl h.1,h.2⟩) (all _ _ _ z hn h))
        · exact .inr (up hd z h)
      · rcases j _ _ _ ⟨hb,ho.1⟩ _ _ _ _ _ _ (.inr hd) z hz with h|h
        · exact .inl (mono _ _ _ _ (fun y h => ⟨.inr h.1,h.2⟩) (all _ _ _ z hn h))
        · exact .inr h
  · rintro id s' n h _ _ _ ⟨he,ho⟩
    have hf : ∃ f v, ∃ k, annotate_exp t (Ident id) = (Lift (Ident id) f v [],k,f) := by
      cases id
      · rw [annotate_exp]
        exact ⟨_,_,_,rfl⟩
      · rw [annotate_exp]
        · exact ⟨_,_,_,rfl⟩
        · intro x h
          cases h
    obtain ⟨f,w,k,hf⟩ := hf
    rw [hf] at he
    cases he
    apply low
    intro b r s m d s1 hl z hz
    rw [lower_exp] at hl
    cases hl
    cases id with
    | Long => simp only [rename_var,exp_free_names] at hz; cases hz
    | Short y =>
      simp only [rename_var,exp_free_names] at hz ⊢
      rcases hz with rfl|hz
      · exact .inl ⟨y,.inl rfl,rfl⟩
      · cases hz
  · rintro o es a n u ha i _ _ _ ⟨he,ho⟩
    rw [annotate_exp, ha] at he
    cases he
    simp only [source_dce.no_Open,every_exp,source_dce.is_Open,not_false_eq_true,true_and] at ho
    apply low
    intro b r s m d s1 hl z hz
    obtain ⟨xs,t1,hx⟩ : ∃ xs t1, lift_exps (if allow_lift o es then m else KeepValue) b r s a = (xs,t1) := ⟨_,_,rfl⟩
    simp only [lower_exp,hx,Prod.mk.injEq] at hl
    obtain ⟨rfl,rfl⟩ := hl
    rw [exp_free_names] at hz ⊢
    exact i _ _ _ ⟨ha,ho⟩ _ _ _ _ _ _ hx z hz
  · rintro l e d a n u ha b' m' v hb i j _ _ _ ⟨he,ho⟩
    rw [annotate_exp, ha, hb] at he
    cases he
    simp only [source_dce.no_Open,every_exp,source_dce.is_Open,not_false_eq_true,true_and] at ho
    apply low
    intro b r s m res s1 hl z hz
    obtain ⟨x,t1,hx⟩ : ∃ x t1, lift_exp m b r s a = (x,t1) := ⟨_,_,rfl⟩
    obtain ⟨y,t2,hy⟩ : ∃ y t2, lift_exp m b r t1 b' = (y,t2) := ⟨_,_,rfl⟩
    simp only [lower_exp,hx,hy,Prod.mk.injEq] at hl
    obtain ⟨rfl,rfl⟩ := hl
    rw [exp_free_names] at hz ⊢
    rcases hz with hz|hz
    · exact (i _ _ _ ⟨ha,ho.1⟩ _ _ _ _ _ _ (.inr hx) z hz).imp (mono _ _ _ _ fun _ => .inl) (up hy z)
    · exact (j _ _ _ ⟨hb,ho.2⟩ _ _ _ _ _ _ (.inr hy) z hz).imp (mono _ _ _ _ fun _ => .inr) id
  · rintro e d g a n u ha b' m' v hb c k w hc i j q _ _ _ ⟨he,ho⟩
    rw [annotate_exp, ha, hb, hc] at he
    cases he
    simp only [source_dce.no_Open,every_exp,source_dce.is_Open,not_false_eq_true,true_and] at ho
    apply low
    intro b r s m res s1 hl z hz
    obtain ⟨x,t1,hx⟩ : ∃ x t1, lift_exp m b r s a = (x,t1) := ⟨_,_,rfl⟩
    obtain ⟨y,t2,hy⟩ : ∃ y t2, lift_exp m b r t1 b' = (y,t2) := ⟨_,_,rfl⟩
    obtain ⟨y',t3,hy'⟩ : ∃ y t2', lift_exp m b r t2 c = (y,t2') := ⟨_,_,rfl⟩
    simp only [lower_exp,hx,hy,hy',Prod.mk.injEq] at hl
    obtain ⟨rfl,rfl⟩ := hl
    rw [exp_free_names] at hz ⊢
    rcases hz with (hz|hz)|hz
    · exact (i _ _ _ ⟨ha,ho.1⟩ _ _ _ _ _ _ (.inr hx) z hz).imp (mono _ _ _ _ fun _ h => .inl (.inl h)) (fun h => up hy' z (up hy z h))
    · exact (j _ _ _ ⟨hb,ho.2.1⟩ _ _ _ _ _ _ (.inr hy) z hz).imp (mono _ _ _ _ fun _ h => .inl (.inr h)) (up hy' z)
    · exact (q _ _ _ ⟨hc,ho.2.2⟩ _ _ _ _ _ _ (.inr hy') z hz).imp (mono _ _ _ _ fun _ => .inr) id
  · rintro o e d a n u ha b' m' v hb i j _ _ _ ⟨he,ho⟩
    rw [annotate_exp, ha, hb] at he
    cases he
    simp only [source_dce.no_Open,every_exp,source_dce.is_Open,not_false_eq_true,true_and] at ho
    apply low
    intro b r s m res s1 hl z hz
    cases o with
    | none =>
      obtain ⟨x,t1,hx⟩ : ∃ x t1, lift_exp m b r s a = (x,t1) := ⟨_,_,rfl⟩
      obtain ⟨y,t2,hy⟩ : ∃ y t2, lift_exp m b r t1 b' = (y,t2) := ⟨_,_,rfl⟩
      simp only [lower_exp,hx,hy,Prod.mk.injEq] at hl
      obtain ⟨rfl,rfl⟩ := hl
      rw [exp_free_names] at hz ⊢
      rcases hz with hz|hz
      · exact (i _ _ _ ⟨ha,ho.1⟩ _ _ _ _ _ _ (.inr hx) z hz).imp (mono _ _ _ _ fun _ => .inl) (up hy z)
      · exact (j _ _ _ ⟨hb,ho.2⟩ _ _ _ _ _ _ (.inr hy) z hz).imp (mono _ _ _ _ fun _ => .inr) id
    | some x' =>
      rw [exp_free_names]
      by_cases hc : m ≠ KeepValue ∧ is_Fun (tree_exp a) ∧ maps_disjoint (tree_fvs a) b
      · obtain ⟨x,t1,hx⟩ : ∃ x t1, lower_exp m b r s a = (x,t1) := ⟨_,_,rfl⟩
        obtain ⟨y,t2,hy⟩ : ∃ y t2, choose_name b x' t1 = (y,t2) := ⟨_,_,rfl⟩
        simp only [lower_exp,if_pos hc,hx,hy] at hl
        rcases j _ _ _ ⟨hb,ho.2⟩ _ _ _ _ _ _ (.inr hl) z hz with ⟨y',hy',hr⟩|hd
        · by_cases hn : x' = y'
          · subst y'
            rw [rename_var_bind] at hr
            cases hr
            have hu := choose_name_used hy
            exact .inr (up hl z hu)
          · rw [rename_var_bind_other hn] at hr
            exact .inl ⟨y',.inr ⟨hy',Ne.symm hn⟩,hr⟩
        · exact .inr hd
      · obtain ⟨x,t1,hx⟩ : ∃ x t1, lift_exp m b r s a = (x,t1) := ⟨_,_,rfl⟩
        obtain ⟨y,t2,hy⟩ : ∃ y t2, lift_exp m (FUPDATE b (x',())) (fdomsub r x') t1 b' = (y,t2) := ⟨_,_,rfl⟩
        simp only [lower_exp,if_neg hc,hx,hy,Prod.mk.injEq] at hl
        obtain ⟨rfl,rfl⟩ := hl
        rw [exp_free_names] at hz
        rcases hz with hz|hz
        · exact (i _ _ _ ⟨ha,ho.1⟩ _ _ _ _ _ _ (.inr hx) z hz).imp (mono _ _ _ _ fun _ => .inl) (up hy z)
        · exact (j _ _ _ ⟨hb,ho.2⟩ _ _ _ _ _ _ (.inr hy) z hz.1).imp
            (fun h => mono _ _ _ _ (fun _ => .inr) (one _ _ _ z hz.2 h)) id
  · rintro e a n u ha i _ _ _ ⟨he,ho⟩
    rw [annotate_exp, ha] at he
    cases he
    simp only [source_dce.no_Open,every_exp,source_dce.is_Open,not_false_eq_true,true_and] at ho
    apply low
    intro b r s m res s1 hl z hz
    obtain ⟨x,t1,hx⟩ : ∃ x t1, lift_exp m b r s a = (x,t1) := ⟨_,_,rfl⟩
    simp only [lower_exp,hx,Prod.mk.injEq] at hl
    obtain ⟨rfl,rfl⟩ := hl
    rw [exp_free_names] at hz ⊢
    exact i _ _ _ ⟨ha,ho⟩ _ _ _ _ _ _ (.inr hx) z hz
  iterate 2
    rintro e ps a n u ha b' m' v hb i j _ _ _ ⟨he,ho⟩
    rw [annotate_exp, ha, hb] at he
    cases he
    simp only [source_dce.no_Open,every_exp,source_dce.is_Open,not_false_eq_true,true_and] at ho
    apply low
    intro b r s m res s1 hl z hz
    obtain ⟨x,t1,hx⟩ : ∃ x t1, lift_exp m b r s a = (x,t1) := ⟨_,_,rfl⟩
    obtain ⟨y,t2,hy⟩ : ∃ y t2, lift_pes m b r t1 (ps.map Prod.fst) b' = (y,t2) := ⟨_,_,rfl⟩
    simp only [lower_exp,hx,hy,Prod.mk.injEq] at hl
    obtain ⟨rfl,rfl⟩ := hl
    rw [exp_free_names] at hz ⊢
    rcases hz with hz|hz
    · exact (i _ _ _ ⟨ha,ho.1⟩ _ _ _ _ _ _ (.inr hx) z hz).imp (mono _ _ _ _ fun _ => .inl) (upp hy z)
    · exact (j _ _ _ ⟨hb,ho.2⟩ _ _ _ _ _ _ hy z hz).imp (mono _ _ _ _ fun _ => .inr) id
  iterate 2
    rintro e d i _ _ _ ⟨he,ho⟩
    rw [annotate_exp] at he
    rw [exp_free_names]
    exact i _ _ _ ⟨he,by simpa [source_dce.no_Open,every_exp,source_dce.is_Open] using ho⟩
  · rintro e sa a n u ha i _ _ _ ⟨he,ho⟩
    rw [annotate_exp, ha] at he
    cases he
    simp only [source_dce.no_Open,every_exp,source_dce.is_Open,not_false_eq_true,true_and] at ho
    apply low
    intro b r s m res s1 hl
    rw [lower_exp] at hl
    rw [exp_free_names]
    exact i _ _ _ ⟨ha,ho⟩ _ _ _ _ _ _ (.inr hl)
  · rintro p e _ _ _ ⟨he,ho⟩
    simp [source_dce.no_Open,every_exp,source_dce.is_Open] at ho
  · rintro _ _ _ ⟨he,ho⟩
    rw [annotate_pes] at he
    cases he
    intro m b r s res s1 hl z hz
    simp [lift_pes] at hl
    rw [hl.1,exp_free_names_pes] at hz
    cases hz
  · rintro p e ps a n u ha b' m' v hb i j _ _ _ ⟨he,ho⟩
    rw [annotate_pes, ha, hb] at he
    cases he
    intro m b r s res s1 hl z hz
    obtain ⟨x,t1,hx⟩ : ∃ x t1, lift_exp m (bind_all (pat_bindings p) b) (delete_all (pat_bindings p) r) s a = (x,t1) := ⟨_,_,rfl⟩
    obtain ⟨y,t2,hy⟩ : ∃ y t2, lift_pes m b r t1 (ps.map Prod.fst) b' = (y,t2) := ⟨_,_,rfl⟩
    simp only [List.map_cons,lift_pes,hx,hy,Prod.mk.injEq] at hl
    obtain ⟨rfl,rfl⟩ := hl
    rw [exp_free_names_pes] at hz ⊢
    rcases hz with hz|hz
    · exact (i _ _ _ ⟨ha,ho.1⟩ _ _ _ _ _ _ (.inr hx) z hz.1).imp
        (fun h => mono _ _ _ _ (fun _ => .inl) (all _ _ _ z hz.2 h)) (upp hy z)
    · exact (j _ _ _ ⟨hb,ho.2⟩ _ _ _ _ _ _ hy z hz).imp (mono _ _ _ _ fun _ => .inr) id
  · rintro _ _ _ ⟨he,ho⟩
    rw [annotate_exps] at he
    cases he
    intro m b r s res s1 hl z hz
    rw [lift_exps] at hl
    cases hl
    rw [exp_free_names_exps] at hz
    cases hz
  · rintro e a n u ha i _ _ _ ⟨he,ho⟩
    rw [annotate_exps, ha] at he
    simp only [if_true] at he
    cases he
    intro m b r s res s1 hl z hz
    obtain ⟨x,t1,hx⟩ : ∃ x t1, lift_exp m b r s a = (x,t1) := ⟨_,_,rfl⟩
    simp only [lift_exps,hx,Prod.mk.injEq] at hl
    obtain ⟨rfl,rfl⟩ := hl
    rw [exp_free_names_exps] at hz ⊢
    rcases hz with hz|hz
    · exact (i _ _ _ ⟨ha,ho.1⟩ _ _ _ _ _ _ (.inr hx) z hz).imp (mono _ _ _ _ fun _ => .inl) id
    · rw [exp_free_names_exps] at hz
      cases hz
  · rintro e es a n u ha hn b' m' v hb i j _ _ _ ⟨he,ho⟩
    simp only [annotate_exps, ha, if_neg hn, hb] at he
    cases he
    intro m b r s res s1 hl z hz
    obtain ⟨x,t1,hx⟩ : ∃ x t1, lift_exp m b r s a = (x,t1) := ⟨_,_,rfl⟩
    obtain ⟨y,t2,hy⟩ : ∃ y t2, lift_exps m b r t1 b' = (y,t2) := ⟨_,_,rfl⟩
    simp only [lift_exps,hx,hy,Prod.mk.injEq] at hl
    obtain ⟨rfl,rfl⟩ := hl
    rw [exp_free_names_exps] at hz ⊢
    rcases hz with hz|hz
    · exact (i _ _ _ ⟨ha,ho.1⟩ _ _ _ _ _ _ (.inr hx) z hz).imp (mono _ _ _ _ fun _ => .inl) (ups hy z)
    · exact (j _ _ _ ⟨hb,ho.2⟩ _ _ _ _ _ _ hy z hz).imp (mono _ _ _ _ fun _ => .inr) id
  · rintro _ _ _ ⟨he,ho⟩
    rw [annotate_funs] at he
    cases he
    rintro b r s ns res s1 ⟨hn,hl⟩ z hz
    cases ns with
    | nil =>
      simp [lift_funs,ZIP] at hl
      rw [hl.1,exp_free_names_funs] at hz
      cases hz
    | cons => simp at hn
  · rintro f y e fs a n u ha b' m' v hb i j _ _ _ ⟨he,ho⟩
    rw [annotate_funs, ha, hb] at he
    cases he
    rintro b r s ns res s1 ⟨hn,hl⟩ z hz
    cases ns with
    | nil => simp at hn
    | cons x ns =>
      simp only [List.map_cons,ZIP] at hl
      rw [lift_funs_cons] at hl
      obtain ⟨d,t1,hx⟩ : ∃ x t1, lift_function_body b r s y a = (x,t1) := ⟨_,_,rfl⟩
      obtain ⟨gs,t2,hy⟩ : ∃ gs t2, lift_funs b r t1 (ZIP (ns,fs.map fun z => z.2.1)) b' = (gs,t2) := ⟨_,_,rfl⟩
      simp only [hx,hy,Prod.mk.injEq] at hl
      obtain ⟨rfl,rfl⟩ := hl
      rw [exp_free_names_funs] at hz ⊢
      rcases hz with hz|hz
      · exact (body a e (i _ _ _ ⟨ha,ho.1⟩) _ _ _ _ _ _ hx z hz.1 hz.2).imp (mono _ _ _ _ fun _ => .inl) (upf hy z)
      · exact (j _ _ _ ⟨hb,ho.2⟩ _ _ _ _ _ _ ⟨by simpa using hn,hy⟩ z hz).imp (mono _ _ _ _ fun _ => .inr) id

theorem _root_.Aux.M8PartA.rel_left {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : LIST_REL R xs ys) {x : α} (hx : x ∈ xs) : ∃ y, y ∈ ys ∧ R x y := by
  induction xs generalizing ys with
  | nil => cases hx
  | cons a xs ih =>
    cases ys with
    | nil => cases h
    | cons b ys =>
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ⟨b,List.mem_cons_self,h.1⟩
      · obtain ⟨y,hy,hr⟩ := ih h.2 hx
        exact ⟨y,List.mem_cons_of_mem _ hy,hr⟩

/- HOL4: annotate_funs t funs = (trees,limit,captures) ∧
  EVERY (λ(f,x,e). source_dce$no_Open e) funs ∧
  LIST_REL (λname renamed.
    rename_var ren (Short name) = (Short renamed:(mlstring,mlstring) id))
    (MAP FST funs) (MAP FST funs') ∧
  lift_funs bound ren st (ZIP (MAP FST funs',MAP (FST o SND) funs)) trees =
    (funs',st1) ⇒
  exp_free_names_funs funs' DIFF set (MAP FST funs') ⊆
    lift_renamed_names ren (exp_free_names_funs funs DIFF set (MAP FST funs)) ∪
    FDOM (SND (SND st1)) -/
theorem lift_rec_free_names : annotate_funs t funs = (trees,limit,captures) ∧
  EVERY (fun z => source_dce.no_Open z.2.2) funs ∧
  LIST_REL (fun name renamed => rename_var ren (Short name) = Short renamed) (funs.map Prod.fst) (funs'.map Prod.fst) ∧
  lift_funs bound ren st (ZIP (funs'.map Prod.fst, funs.map fun z => z.2.1)) trees = (funs',st1) →
  SUBSET (DIFF (exp_free_names_funs funs') (LIST_TO_SET (funs'.map Prod.fst)))
    (UNION (lift_renamed_names ren (DIFF (exp_free_names_funs funs) (LIST_TO_SET (funs.map Prod.fst))))
      (FDOM (Prod.snd (Prod.snd st1)))) := by
  rintro ⟨ha,ho,hr,hl⟩ z ⟨hz,hn⟩
  have hlen : LENGTH (funs'.map Prod.fst) = LENGTH funs := by
    have := lift_output_lengths.2.2 _ _ _ _ _ _ _ hl
    have h2 := annotate_LENGTH.2.2 _ _ _ _ _ ha
    clear hl hz hn ha ho
    generalize hx : funs.map Prod.fst = xs at hr
    have h3 : LENGTH xs = LENGTH funs := by rw [← hx]; simp
    rw [← h3]
    generalize funs'.map Prod.fst = ys at hr
    clear hx h3 this
    induction xs generalizing ys with
    | nil => cases ys with
      | nil => rfl
      | cons => cases hr
    | cons x xs ih =>
      cases ys with
      | nil => cases hr
      | cons y ys => exact congrArg Nat.succ (ih ys hr.2)
  rcases lift_annotated_free_names.2.2.2 _ _ _ _ _ ⟨ha,ho⟩ _ _ _ _ _ _ ⟨hlen,hl⟩ z hz with ⟨y,hy,he⟩|h
  · refine .inl ⟨y,⟨hy,fun hm => ?_⟩,he⟩
    obtain ⟨w,hw,h⟩ := Aux.M8PartA.rel_left hr hm
    rw [he] at h
    cases h
    exact hn hw
  · exact .inr h

/- HOL4: annotate_funs t funs = (trees,limit,captures) ∧
  EVERY (λ(f,x,e). source_dce$no_Open e) funs ∧
  LIST_REL (λname renamed.
    rename_var ren (Short name) = (Short renamed:(mlstring,mlstring) id))
    (MAP FST funs) (MAP FST funs') ∧
  lift_funs bound ren (n,ds,used)
    (ZIP (MAP FST funs',MAP (FST o SND) funs)) trees = (funs',n1,ds1,used1) ∧
  lift_state_decs_avoid (n1,ds1,used1) (n2,ds2,used2) ∧
  lift_global_decs (REVERSE ds1) base initial ∧
  lift_global_decs (REVERSE ds2) base final ∧
  (∀original name.
    original ∈ exp_free_names_funs funs DIFF set (MAP FST funs) ∧
    rename_var ren (Short original) = (Short name:(mlstring,mlstring) id) ⇒
    name ∈ FDOM used ∨ IS_SOME (ALOOKUP locals name)) ∧
  (∀name. id = Short name ⇒
    name ∈ exp_free_names_funs funs' DIFF set (MAP FST funs')) ⇒
  [HOL4 proof text removed]
    nsLookup (nsBindList locals initial.v) id -/
theorem lift_rec_decs_lookup : annotate_funs t funs = (trees,limit,captures) ∧
  EVERY (fun z => source_dce.no_Open z.2.2) funs ∧
  LIST_REL (fun name renamed => rename_var ren (Short name) = Short renamed) (funs.map Prod.fst) (funs'.map Prod.fst) ∧
  lift_funs bound ren (n,ds,used) (ZIP (funs'.map Prod.fst, funs.map fun z => z.2.1)) trees = (funs',n1,ds1,used1) ∧
  lift_state_decs_avoid (n1,ds1,used1) (n2,ds2,used2) ∧ lift_global_decs (REVERSE ds1) base initial ∧
  lift_global_decs (REVERSE ds2) base final ∧
  (∀ original name, DIFF (exp_free_names_funs funs) (LIST_TO_SET (funs.map Prod.fst)) original ∧
    rename_var ren (Short original) = Short name → FDOM used name ∨ IS_SOME (ALOOKUP locals name)) ∧
  (∀ name, i = Short name → DIFF (exp_free_names_funs funs') (LIST_TO_SET (funs'.map Prod.fst)) name) →
  nsLookup (nsBindList locals final.v) i = nsLookup (nsBindList locals initial.v) i := by
  rintro ⟨ha,ho,hr,hl,hd,hi,hf,hp,hn⟩
  refine lift_state_decs_avoid_lookup ⟨hd,hi,hf,fun x hx => ?_⟩
  rcases lift_rec_free_names ⟨ha,ho,hr,hl⟩ x (hn x hx) with ⟨y,hy,he⟩|h
  · exact (hp y x ⟨hy,he⟩).imp ((lift_exp_state_extends.2.2.2.2 _ _ _ _ _ _ _ hl).2.1 x) id
  · exact .inl h

/- HOL4: lift_funs bound ren st fs trees = (funs,n1,ds1,used1) ∧
  LENGTH fs ≤ LENGTH trees ∧ index < LENGTH fs ∧
  EVERY (tree_names_bounded limit) trees ∧ limit ≤ FST st ∧
  lift_state_fresh st ∧ lift_global_decs (REVERSE ds1) base target ⇒
  ∃before after before_env after_env.
    lift_funs bound ren st (TAKE index fs) (TAKE index trees) =
      (TAKE index funs,before) ∧
    lift_function_body bound ren before (SND (EL index fs)) (EL index trees) =
      (SND (SND (EL index funs)),after) ∧
    lift_state_extends st before ∧ lift_state_extends after (n1,ds1,used1) ∧
    lift_state_fresh before ∧ lift_state_fresh after ∧
    lift_state_decs_avoid st before ∧ lift_state_decs_avoid before after ∧
    lift_state_decs_avoid after (n1,ds1,used1) ∧
    lift_global_decs (REVERSE (FST (SND before))) base before_env ∧
    lift_global_decs (REVERSE (FST (SND after))) base after_env ∧
    (∀locals id. (∀name. id = Short name ⇒
        name ∈ FDOM (SND (SND after)) ∨ IS_SOME (ALOOKUP locals name)) ⇒
      nsLookup (nsBindList locals target.v) id =
        nsLookup (nsBindList locals after_env.v) id) -/
theorem lift_funs_body_trace_lookup : lift_funs bound ren st fs trees = (funs,n1,ds1,used1) ∧
  LENGTH fs ≤ LENGTH trees ∧ index < LENGTH fs ∧
  EVERY (tree_names_bounded limit) trees ∧ limit ≤ Prod.fst st ∧
  lift_state_fresh st ∧ lift_global_decs (REVERSE ds1) base target →
  ∃ before after before_env after_env,
    lift_funs bound ren st (TAKE index fs) (TAKE index trees) =
      (TAKE index funs,before) ∧
    lift_function_body bound ren before (Prod.snd (EL index fs)) (EL index trees) =
      (Prod.snd (Prod.snd (EL index funs)),after) ∧
    lift_state_extends st before ∧ lift_state_extends after (n1,ds1,used1) ∧
    lift_state_fresh before ∧ lift_state_fresh after ∧
    lift_state_decs_avoid st before ∧ lift_state_decs_avoid before after ∧
    lift_state_decs_avoid after (n1,ds1,used1) ∧
    lift_global_decs (REVERSE (Prod.fst (Prod.snd before))) base before_env ∧
    lift_global_decs (REVERSE (Prod.fst (Prod.snd after))) base after_env ∧
    (∀ locals i, (∀ name, i = Short name →
        name ∈ FDOM (Prod.snd (Prod.snd after)) ∨ IS_SOME (ALOOKUP locals name)) →
      nsLookup (nsBindList locals target.v) i =
        nsLookup (nsBindList locals after_env.v) i) := by
  rintro ⟨h,hl,hi,ht,hn,hf,hg⟩
  obtain ⟨u,w,h1,h2,h3,h4,h5⟩ := lift_funs_body_trace _ _ _ _ _ _ _ _ ⟨h,hl,hi⟩
  have hm := (Aux.PartB_EVERY_iff _ _).mp ht
  have hi' : index < trees.length := Nat.lt_of_lt_of_le hi hl
  obtain ⟨f1,a1⟩ := (lift_exp_fresh (limit := limit)).2.2.2.2 _ _ _ _ _ _ _
    ⟨h3,(Aux.PartB_EVERY_iff _ _).mpr (fun x hx => hm x (List.mem_of_mem_take hx)),hn,hf⟩
  have n1 : limit ≤ u.1 := Nat.le_trans hn h1.1
  have tb : tree_names_bounded limit (EL index trees) := by
    rw [Aux.PartB_EL_eq _ _ hi']
    exact hm _ (List.getElem_mem _)
  obtain ⟨f2,a2⟩ := lift_function_body_fresh ⟨h4,tb,n1,f1⟩
  have x2 := lift_function_body_state_extends h4
  obtain ⟨f3,a3⟩ := (lift_exp_fresh (limit := limit)).2.2.2.2 _ _ _ _ _ _ _
    ⟨h5,(Aux.PartB_EVERY_iff _ _).mpr (fun x hx => hm x (List.mem_of_mem_drop hx)),Nat.le_trans n1 x2.1,f2⟩
  rcases w with ⟨wn,wd,wu⟩
  rcases u with ⟨un,ud,uu⟩
  obtain ⟨e2,_,_,g2,_⟩ := lift_global_decs_state_prefix ⟨h2,hg⟩
  obtain ⟨e1,_,_,g1,_⟩ := lift_global_decs_state_prefix ⟨x2,g2⟩
  exact ⟨(un,ud,uu),(wn,wd,wu),e1,e2,h3,h4,h1,h2,f1,f2,a1,a2,a3,g1,g2,
    fun ls i hh => lift_state_decs_avoid_lookup ⟨a3,g2,hg,hh⟩⟩

/- HOL4: ∀funs name arg body. MEM (name,arg,body) funs ⇒
    name ∈ exp_names_funs funs ∧ arg ∈ exp_names_funs funs ∧
    exp_names body ⊆ exp_names_funs funs -/
theorem exp_names_funs_member : ∀ funs name arg body, MEM (name,arg,body) funs →
  name ∈ exp_names_funs funs ∧ arg ∈ exp_names_funs funs ∧ SUBSET (exp_names body) (exp_names_funs funs) := by
  intro fs
  induction fs with
  | nil => simp
  | cons p fs ih =>
    rcases p with ⟨f,x,b⟩
    intro g y e h
    rw [exp_names_funs]
    rcases List.mem_cons.mp h with h|h
    · cases h
      exact ⟨.inl rfl,.inr (.inl rfl),fun _ hm => .inr (.inr (.inl hm))⟩
    · obtain ⟨hf,hx,he⟩ := ih _ _ _ h
      exact ⟨.inr (.inr (.inr hf)),.inr (.inr (.inr hx)),fun z hm => .inr (.inr (.inr (he z hm)))⟩

/- HOL4: (∀source arg body target body' value value'.
    lift_function_certificate lift_runtime_rel source arg body target body' ∧
    lift_runtime_rel value value' ⇒
    P (source with v := nsBind arg value source.v) body
      (target with v := nsBind arg value' target.v) body') ∧
  (∀source funs target funs' ren name name' arg body body' value value'.
    lift_rec_certificate lift_runtime_rel source funs target funs' ren ∧
    rename_var ren (Short name) = (Short name':(mlstring,mlstring) id) ∧
    find_recfun name funs = SOME (arg,body) ∧
    find_recfun name' funs' = SOME (arg,body') ∧ lift_runtime_rel value value' ⇒
    P (source with v := nsBind arg value (build_rec_env funs source source.v)) body
      (target with v := nsBind arg value' (build_rec_env funs' target target.v)) body') ∧
  (∀source target body. lift_runtime_env lift_runtime_rel source target ⇒
    P source body target body) ⇒
  ∀values values'. LIST_REL lift_runtime_rel values values' ⇒
    OPTREL (λ(env,body) (env',body'). P env body env' body')
      (do_opapp values) (do_opapp values') -/
theorem lift_runtime_rel_opapp (P : (EnvV × exp) → (EnvV × exp) → Prop) :
  ((∀ source arg body target body' value value',
    lift_function_certificate lift_runtime_rel source arg body target body' ∧ lift_runtime_rel value value' →
    P ({source with v := nsBind arg value source.v}, body) ({target with v := nsBind arg value' target.v}, body')) ∧
   (∀ source funs target funs' ren name name' arg body body' value value',
    lift_rec_certificate lift_runtime_rel source funs target funs' ren ∧
    rename_var ren (Short name) = Short name' ∧ find_recfun name funs = some (arg,body) ∧
    find_recfun name' funs' = some (arg,body') ∧ lift_runtime_rel value value' →
    P ({source with v := nsBind arg value (build_rec_env funs source source.v)}, body)
      ({target with v := nsBind arg value' (build_rec_env funs' target target.v)}, body')) ∧
   (∀ source target body, lift_runtime_env lift_runtime_rel source target → P (source,body) (target,body))) →
  ∀ values values', LIST_REL lift_runtime_rel values values' →
    OPTREL P (do_opapp values) (do_opapp values') := by
  rintro ⟨h1,h2,h3⟩ vs vs' h
  have main := lift_value_rel_opapp (lift_closure_certificate lift_runtime_rel) (lift_runtime_env lift_runtime_rel) P vs vs'
  rw [lift_runtime_rel_value_rel] at main
  apply main
  refine ⟨?_,h⟩
  rintro f f' a a' ⟨hc,ha⟩
  rcases hc with ⟨s,x,e,t,d,rfl,rfl,hc⟩|⟨s,x,e,t,rfl,rfl,hc⟩|
    ⟨s,fs,x,t,gs,y,r,rfl,rfl,hc,hx,hy,hr⟩|⟨s,fs,x,t,rfl,rfl,hc⟩
  · exact h1 _ _ _ _ _ _ _ ⟨hc,ha⟩
  · exact h3 _ _ _ (lift_runtime_env_bind ⟨hc,ha⟩)
  · have hd : ALL_DISTINCT (fs.map Prod.fst) ∧ ALL_DISTINCT (gs.map Prod.fst) := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hd,hd',_⟩ := hc
      exact ⟨hd,hd'⟩
    cases hf : find_recfun x fs with
    | none =>
      have := (find_recfun_defined fs x).mpr hx
      rw [hf] at this
      cases this
    | some p =>
      rcases p with ⟨arg,body⟩
      obtain ⟨_,d,_,_,_,hg⟩ := lift_rec_certificate_find_recfun_index ⟨hc,hf,hr⟩
      simp only [do_opapp]
      rw [if_pos (show ALL_DISTINCT (MAP (fun x => x.1) fs) from hd.1),
        if_pos (show ALL_DISTINCT (MAP (fun x => x.1) gs) from hd.2),hf,hg]
      exact h2 _ _ _ _ r _ _ _ _ _ _ _ ⟨hc,hr,hf,hg,ha⟩
  · simp only [do_opapp]
    split
    · cases hf : find_recfun x fs with
      | none => trivial
      | some p => exact h3 _ _ _ (lift_runtime_env_bind ⟨lift_runtime_env_build_rec_env hc,ha⟩)
    · trivial

/- HOL4: lift_closure_certificate lift_runtime_rel value value' ⇒
  lift_runtime_rel value value' -/
theorem lift_closure_certificate_runtime_rel : lift_closure_certificate lift_runtime_rel value value' →
  lift_runtime_rel value value' := by
  intro h
  rw [lift_runtime_rel_unfold]
  obtain ⟨_,_,_,_,hf,hr,_⟩ := lift_value_rel_cases_l
  rcases h with ⟨s,x,e,t,d,rfl,rfl,hc⟩|⟨s,x,e,t,rfl,rfl,hc⟩|
    ⟨s,fs,x,t,gs,y,r,rfl,rfl,hc⟩|⟨s,fs,x,t,rfl,rfl,hc⟩
  · exact (hf _ _ _ _ _ _).mpr ⟨_,_,_,rfl,.inl ⟨_,_,_,_,_,rfl,rfl,hc⟩⟩
  · exact (hf _ _ _ _ _ _).mpr ⟨_,_,_,rfl,.inr (.inl ⟨_,_,_,_,rfl,rfl,hc⟩)⟩
  · exact (hr _ _ _ _ _ _).mpr ⟨_,_,_,rfl,.inr (.inr (.inl ⟨_,_,_,_,_,_,r,rfl,rfl,hc⟩))⟩
  · exact (hr _ _ _ _ _ _).mpr ⟨_,_,_,rfl,.inr (.inr (.inr ⟨_,_,_,_,rfl,rfl,hc⟩))⟩

/- HOL4: lift_function_certificate lift_runtime_rel env x e env' e' ⇒
  lift_runtime_rel (Closure env x e) (Closure env' x e') -/
theorem lift_runtime_rel_function_closure : lift_function_certificate lift_runtime_rel env x e env' e' →
  lift_runtime_rel (Closure env x e) (Closure env' x e') := by
  intro h
  exact lift_closure_certificate_runtime_rel (.inl ⟨_,_,_,_,_,rfl,rfl,h⟩)

/- HOL4: lift_runtime_env R env env' ∧ lift_runtime_env R delta delta' ⇒
  lift_runtime_env R (extend_dec_env delta env) (extend_dec_env delta' env') -/
theorem lift_runtime_env_extend : lift_runtime_env R env env' ∧ lift_runtime_env R delta delta' →
  lift_runtime_env R (extend_dec_env delta env) (extend_dec_env delta' env') := by
  rintro ⟨he,hd⟩
  rw [lift_runtime_env_namespace] at he hd ⊢
  exact ⟨by simp [extend_dec_env,he.1,hd.1],
    namespaceProps.nsAll2_nsAppend _ _ _ _ _ ⟨hd.2,he.2⟩⟩

/- HOL4: lift_runtime_env R env env' ∧
  LIST_REL (λa b. FST a = FST b ∧ R (SND a) (SND b)) bindings bindings' ⇒
  lift_runtime_env R
    {env with v := nsAppend (alist_to_ns bindings) env.v}
    {env' with v := nsAppend (alist_to_ns bindings') env'.v} -/
theorem lift_runtime_env_bindings : lift_runtime_env R env env' ∧
  LIST_REL (fun a b => a.1 = b.1 ∧ R a.2 b.2) bindings bindings' →
  lift_runtime_env R
    {env with v := nsAppend (alist_to_ns bindings) env.v}
    {env' with v := nsAppend (alist_to_ns bindings') env'.v} := by
  rintro ⟨h,hr⟩
  induction bindings generalizing bindings' with
  | nil =>
    cases bindings' with
    | nil => rcases env with ⟨⟨_,_⟩,_⟩; rcases env' with ⟨⟨_,_⟩,_⟩; exact h
    | cons => cases hr
  | cons a xs ih =>
    cases bindings' with
    | nil => cases hr
    | cons b ys =>
      rcases a with ⟨x,u⟩
      rcases b with ⟨y,v⟩
      simp only [LIST_REL] at hr
      rcases hr with ⟨⟨rfl,hv⟩,ht⟩
      have hh := lift_runtime_env_bind (name := x) ⟨ih ht,hv⟩
      rcases env with ⟨⟨_,_⟩,_⟩
      rcases env' with ⟨⟨_,_⟩,_⟩
      exact hh

/- HOL4: lift_runtime_env R env env' ⇒
  OPTREL (lift_runtime_env R) (open_dec_env path env) (open_dec_env path env') -/
theorem lift_runtime_env_open : lift_runtime_env R env env' →
  OPTREL (lift_runtime_env R) (open_dec_env path env) (open_dec_env path env') := by
  intro h
  have hn := (lift_runtime_env_namespace.mp h).2
  unfold open_dec_env
  rw [h.1]
  cases he : nsOpen path env.v with
  | none =>
    have he' : nsOpen path env'.v = none := by
      unfold nsOpen at *
      split at he <;> simp_all only [if_true,if_false,not_false_eq_true]
      exact (h.2.1 path).mp he
    rw [he']
    trivial
  | some v =>
    obtain ⟨w,hw,hr⟩ := namespaceProps.nsAll2_after_nsOpen _ _ _ _ _ ⟨hn,he⟩
    rw [hw]
    cases nsOpen path env'.c
    · trivial
    · exact lift_runtime_env_namespace.mpr ⟨rfl,hr⟩

/- HOL4: (∀value value'. success_rel value value' ⇒ success_rel' value value') ∧
  lift_eval_result_rel R D success_rel
    (source_eval:'ffi evalSem$state # ('a,v) result) target_eval ⇒
  lift_eval_result_rel R D success_rel' source_eval target_eval -/
theorem lift_eval_result_rel_mono :
  (∀ value value', success_rel value value' → success_rel' value value') ∧
  lift_eval_result_rel R D success_rel source_eval target_eval →
  lift_eval_result_rel R D success_rel' source_eval target_eval := by
  rintro ⟨hm,hs,hr⟩
  refine ⟨hs,?_⟩
  generalize source_eval.2 = x at *
  generalize target_eval.2 = y at *
  rcases x with a|(_|_) <;> rcases y with b|(_|_) <;>
    first | exact hr | exact hm _ _ hr

/- HOL4: lift_renaming_wf ren used ∧
  rename_var ren (Short original) = (Short mapped:(mlstring,mlstring) id) ⇒
  original = mapped ∨ mapped ∈ FDOM used -/
theorem rename_var_used_or_original : lift_renaming_wf ren used ∧
  rename_var ren (Short original) = (Short mapped: IdN) →
  original = mapped ∨ mapped ∈ FDOM used := by
  rintro ⟨hw,h⟩
  simp only [rename_var] at h
  cases he : FLOOKUP ren original <;> rw [he] at h <;> cases h
  · exact Or.inl rfl
  · exact Or.inr (hw.1 _ _ he)

theorem _root_.Aux.M8PartA.alook_mem {α β : Type} {l : List (α × β)} {x : α} {w : β}
    (h : ALOOKUP l x = some w) : (x,w) ∈ l := by
  induction l with
  | nil => cases h
  | cons p l ih =>
    rcases p with ⟨a,b⟩
    by_cases ha : a = x
    · simp only [ALOOKUP,if_pos ha,Option.some.injEq] at h
      rw [ha,h]
      exact List.mem_cons_self
    · simp only [ALOOKUP,if_neg ha] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem _root_.Aux.M8PartA.alook_append {α β : Type} (l m : List (α × β)) (x : α) :
    ALOOKUP (l ++ m) x = (ALOOKUP l x).or (ALOOKUP m x) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨a,b⟩
    by_cases ha : a = x <;> simp [ALOOKUP,ha,ih]

theorem _root_.Aux.M8PartA.dom_bind {xs : List mlstring} {f : Names} {x : mlstring} :
    FDOM (bind_all xs f) x ↔ x ∈ xs ∨ FDOM f x := by
  change (FLOOKUP (bind_all xs f) x).isSome ↔ _
  rw [bind_all_lookup]
  by_cases hx : x ∈ xs <;> simp [hx,FDOM,FLOOKUP]

theorem _root_.Aux.M8PartA.dom_restrict {f b : Names} {x : mlstring} :
    FDOM (DRESTRICT f (COMPL (FDOM b))) x ↔ FDOM f x ∧ ¬ FDOM b x := by
  by_cases h : COMPL (FDOM b) x
  · have h' : ¬ FDOM b x := h
    simp only [FDOM,DRESTRICT,if_pos h] at h' ⊢
    simp [h']
  · have h' : FDOM b x := Classical.byContradiction h
    simp only [FDOM,DRESTRICT,if_neg h] at h' ⊢
    simp [h']

theorem _root_.Aux.M8PartA.disj {s t : set varN} (h : DISJOINT s t) {x : varN} (hs : s x) : ¬ t x :=
  fun ht => show False from Eq.mp (congrFun h x) ⟨hs,ht⟩

theorem _root_.Aux.M8PartA.scope_unused {α : Type} {R : v → α → Prop} {f b : Names} {r : Ren} {s : St} {a : EnvV}
    {g : sem_env α} {ls : List (varN × α)} {x : varN} (h : lift_scope R f b r s a g ls)
    (hu : FLOOKUP s.2.2 x = none) (hb : FLOOKUP b x = none) : ALOOKUP ls x = none := by
  cases he : ALOOKUP ls x with
  | none => rfl
  | some w =>
    exfalso
    have hu' : ¬ FDOM s.2.2 x := by change ¬ (FLOOKUP s.2.2 x).isSome; simp [hu]
    have hb' : ¬ FDOM b x := by change ¬ (FLOOKUP b x).isSome; simp [hb]
    rcases h.2.2.2.1 _ _ (Aux.M8PartA.alook_mem he) with hd|⟨z,hz,hr⟩
    · exact hu' hd
    · rcases Aux.M8PartA.rename_cases ⟨h.1,hr⟩ with rfl|hd
      · exact hb' hz
      · exact hu' hd

theorem _root_.Aux.M8PartA.renamed_rel {α : Type} {R : v → α → Prop} {ren : Ren} {fvs C : Names}
    {env : EnvV} {env' : sem_env α} {bs : List (varN × v)} {cs ls : List (varN × α)}
    (he : lift_env_rel R C ren env {env' with v := nsBindList ls env'.v})
    (hc : ∀ x, FDOM fvs x ∧ x ∉ bs.map Prod.fst → FDOM C x)
    (hl : ∀ x, x ∈ cs.map Prod.fst → ALOOKUP ls x = none)
    (hm : ∀ x y, FDOM fvs x ∧ rename_var ren (Short x) = (Short y : IdN) →
      (x ∈ bs.map Prod.fst ↔ y ∈ cs.map Prod.fst) ∧
      (x ∈ bs.map Prod.fst → OPTREL R (ALOOKUP bs x) (ALOOKUP cs y))) :
    lift_env_rel R fvs ren {env with v := nsBindList bs env.v}
      {env' with v := nsBindList ls (nsBindList cs env'.v)} := by
  refine ⟨he.1,?_,?_⟩
  · intro m i
    have := he.2.1 m i
    simp only [namespaceProps.nsBindList_long_lookup] at this ⊢
    exact this
  · intro x hx
    obtain ⟨y,hy⟩ : ∃ y, rename_var ren (Short x) = Short y := ⟨_,rfl⟩
    obtain ⟨h1,h2⟩ := hm x y ⟨hx,hy⟩
    rw [hy]
    simp only [Aux.M8PartA.bind_short]
    by_cases hb : x ∈ bs.map Prod.fst
    · rw [hl y (h1.mp hb)]
      change OPTREL R _ ((ALOOKUP cs y).or _)
      exact Aux.M8PartA.optrel_or (h2 hb) (fun h => absurd hb (Aux.M8PartA.alook_none.mp h))
    · have := he.2.2 x (hc x ⟨hx,hb⟩)
      rw [hy] at this
      simp only [Aux.M8PartA.bind_short] at this
      rw [Aux.M8PartA.alook_none.mpr hb,Aux.M8PartA.alook_none.mpr (fun h => hb (h1.mpr h))]
      exact this

theorem _root_.Aux.M8PartA.scope_globals {α : Type} {R : v → α → Prop} {captures bound : Names} {ren : Ren}
    {n : Nat} {ds : List dec} {used : Names} {source : EnvV} {global : sem_env α}
    {locals bs' : List (varN × α)} {bs : List (varN × v)}
    (hs : lift_scope R (delete_all (bs.map Prod.fst) captures) bound ren (n,ds,used) source global locals)
    (nb : ∀ x, x ∈ bs.map Prod.fst → ¬ FDOM bound x)
    (hu : ∀ x, x ∈ bs'.map Prod.fst → FDOM used x)
    (hi : ∀ x y, FDOM captures x ∧ rename_var ren (Short x) = (Short y : IdN) →
      (x ∈ bs.map Prod.fst ↔ y ∈ bs'.map Prod.fst))
    (ho : ∀ x y, FDOM captures x ∧ x ∈ bs.map Prod.fst ∧ rename_var ren (Short x) = (Short y : IdN) →
      OPTREL R (ALOOKUP bs x) (ALOOKUP bs' y))
    (hl : ∀ x, x ∈ bs'.map Prod.fst → ALOOKUP locals x = none)
    (hk : ∀ x k, x ∈ bs'.map Prod.fst ∧ n ≤ k → x ≠ make_name k) :
    lift_scope R captures bound ren (n,ds,used) {source with v := nsBindList bs source.v}
      {global with v := nsBindList bs' global.v} locals := by
  obtain ⟨hw,he,hg,hls,hb,hc,hn,hkk⟩ := hs
  refine ⟨hw,?_,?_,hls,?_,?_,?_,hkk⟩
  · exact Aux.M8PartA.renamed_rel he (fun x h => Aux.M8PartA.dom_delete.mpr h) hl
      (fun x y h => ⟨hi x y h,fun hx => ho x y ⟨h.1,hx,h.2⟩⟩)
  · exact Aux.M8PartA.renamed_rel (ls := []) hg
      (fun x h => by
        obtain ⟨h1,h2⟩ := Aux.M8PartA.dom_restrict.mp h.1
        exact Aux.M8PartA.dom_restrict.mpr ⟨Aux.M8PartA.dom_delete.mpr ⟨h1,h.2⟩,h2⟩) (fun _ _ => rfl)
      (fun x y h => by
        obtain ⟨h1,h2⟩ := Aux.M8PartA.dom_restrict.mp h.1
        exact ⟨hi x y ⟨h1,h.2⟩,fun hx => ho x y ⟨h1,hx,h.2⟩⟩)
  · rintro x y ⟨hx,hb',hr⟩
    exact hb x y ⟨Aux.M8PartA.dom_delete.mpr ⟨hx,fun h => nb x h hb'⟩,hb',hr⟩
  · rintro x ⟨hx,hb'⟩
    by_cases hm : x ∈ bs.map Prod.fst
    · exact ⟨_,rfl,hu _ ((hi x _ ⟨hx,rfl⟩).mp hm)⟩
    · exact hc x ⟨Aux.M8PartA.dom_delete.mpr ⟨hx,hm⟩,hb'⟩
  · rintro x k ⟨hx,hk'⟩ hr
    by_cases hm : x ∈ bs.map Prod.fst
    · exact hk _ k ⟨(hi x _ ⟨hx,hr⟩).mp hm,hk'⟩ rfl
    · exact hn x k ⟨Aux.M8PartA.dom_delete.mpr ⟨hx,hm⟩,hk'⟩ hr

theorem _root_.Aux.M8PartA.scope_move {α : Type} {R : v → α → Prop} {f b : Names} {r r' : Ren}
    {n n' : Nat} {ds ds' : List dec} {u u' : Names} {a : EnvV} {g : sem_env α} {ls : List (varN × α)}
    (h : lift_scope R f b r (n,ds,u) a g ls) (hw : lift_renaming_wf r' u') (hu : SUBSET (FDOM u) (FDOM u'))
    (hn : n ≤ n') (he : ∀ x, FDOM f x ∨ FDOM b x → rename_var r' (Short x) = (rename_var r (Short x) : IdN)) :
    lift_scope R f b r' (n',ds',u') a g ls := by
  obtain ⟨_,h1,h2,h3,h4,h5,h6,h7⟩ := h
  refine ⟨hw,⟨h1.1,h1.2.1,?_⟩,⟨h2.1,h2.2.1,?_⟩,?_,?_,?_,?_,fun k hk => h7 k (Nat.le_trans hn hk)⟩
  · intro x hx
    rw [he x (.inl hx)]
    exact h1.2.2 x hx
  · intro x hx
    rw [he x (.inl (Aux.M8PartA.dom_restrict.mp hx).1)]
    exact h2.2.2 x hx
  · intro x w hx
    rcases h3 x w hx with h|⟨z,hz,hr⟩
    · exact .inl (hu _ h)
    · exact .inr ⟨z,hz,(he _ (.inr hz)).trans hr⟩
  · rintro x y ⟨hx,hb,hr⟩
    rw [he x (.inl hx)] at hr
    exact h4 x y ⟨hx,hb,hr⟩
  · rintro x ⟨hx,hb⟩
    rw [he x (.inl hx)]
    obtain ⟨y,hy,hz⟩ := h5 x ⟨hx,hb⟩
    exact ⟨y,hy,hu _ hz⟩
  · rintro x k ⟨hx,hk⟩
    rw [he x (.inl hx)]
    exact h6 x k ⟨hx,Nat.le_trans hn hk⟩

theorem _root_.Aux.M8PartA.ren_delete {names : List varN} {ren : Ren} {x : varN} (h : x ∉ names) :
    rename_var (delete_all names ren) (Short x) = (rename_var ren (Short x) : IdN) := by
  rw [rename_var_delete_all,if_neg h]

theorem _root_.Aux.M8PartA.scope_locals {α : Type} {R : v → α → Prop} {captures bound : Names} {ren : Ren}
    {n : Nat} {ds : List dec} {used : Names} {source : EnvV} {global : sem_env α}
    {locals bs' : List (varN × α)} {bs : List (varN × v)}
    (hs : lift_scope R (delete_all (bs.map Prod.fst) captures) bound ren (n,ds,used) source global locals)
    (hr : LIST_REL (fun x y => x.1 = y.1 ∧ R x.2 y.2) bs bs')
    (hb : ∀ x, x ∈ bs.map Prod.fst → bump x 0 ≤ n)
    (hn : ∀ x y, FDOM captures x ∧ x ∉ bs.map Prod.fst ∧ y ∈ bs.map Prod.fst →
      rename_var ren (Short x) ≠ (Short y : IdN)) :
    lift_scope R captures (bind_all (bs.map Prod.fst) bound) (delete_all (bs.map Prod.fst) ren) (n,ds,used)
      {source with v := nsBindList bs source.v} global (bs' ++ locals) := by
  obtain ⟨hw,he,hg,hls,hbo,hu,hk,hkk⟩ := hs
  have nm := Aux.M8PartA.rel_names hr
  have ri : ∀ x, x ∈ bs.map Prod.fst → rename_var (delete_all (bs.map Prod.fst) ren) (Short x) = (Short x : IdN) := by
    intro x hx
    rw [rename_var_delete_all,if_pos hx]
  refine ⟨lift_renaming_wf_delete_all hw,?_,⟨hg.1,?_,?_⟩,?_,?_,?_,?_,?_⟩
  · have h1 := lift_env_rel_bindings R bs bs' captures ren source {global with v := nsBindList locals global.v} ⟨hr,he,hn⟩
    have h2 : nsBindList (bs' ++ locals) global.v = nsBindList bs' (nsBindList locals global.v) := by
      simp [nsBindList,FOLDR]
    rw [h2]
    exact h1
  · intro m i
    have := hg.2.1 m i
    simp only [namespaceProps.nsBindList_long_lookup]
    exact this
  · intro x hx
    obtain ⟨h1,h2⟩ := Aux.M8PartA.dom_restrict.mp hx
    have h3 : x ∉ bs.map Prod.fst := fun h => h2 (Aux.M8PartA.dom_bind.mpr (.inl h))
    simp only [Aux.M8PartA.bind_short]
    rw [Aux.M8PartA.alook_none.mpr h3,Aux.M8PartA.ren_delete h3]
    exact hg.2.2 x (Aux.M8PartA.dom_restrict.mpr ⟨Aux.M8PartA.dom_delete.mpr ⟨h1,h3⟩,
      fun h => h2 (Aux.M8PartA.dom_bind.mpr (.inr h))⟩)
  · intro x w hm
    rcases List.mem_append.mp hm with h|h
    · have hx : x ∈ bs.map Prod.fst := by
        rw [← nm]
        exact List.mem_map.mpr ⟨_,h,rfl⟩
      exact .inr ⟨x,Aux.M8PartA.dom_bind.mpr (.inl hx),ri x hx⟩
    · rcases hls x w h with h|⟨z,hz,hzr⟩
      · exact .inl h
      · by_cases hzm : z ∈ bs.map Prod.fst
        · rcases Aux.M8PartA.rename_cases ⟨hw,hzr⟩ with rfl|hd
          · exact .inr ⟨z,Aux.M8PartA.dom_bind.mpr (.inl hzm),ri z hzm⟩
          · exact .inl hd
        · exact .inr ⟨z,Aux.M8PartA.dom_bind.mpr (.inr hz),(Aux.M8PartA.ren_delete hzm).trans hzr⟩
  · rintro x y ⟨hx,hb',hr'⟩
    rw [Aux.M8PartA.alook_append]
    by_cases hm : x ∈ bs.map Prod.fst
    · rw [ri x hm] at hr'
      cases hr'
      cases h : ALOOKUP bs' x with
      | none => exact absurd (by rw [nm]; exact hm) (Aux.M8PartA.alook_none.mp h)
      | some => trivial
    · rw [Aux.M8PartA.ren_delete hm] at hr'
      have := hbo x y ⟨Aux.M8PartA.dom_delete.mpr ⟨hx,hm⟩,(Aux.M8PartA.dom_bind.mp hb').resolve_left hm,hr'⟩
      cases h : ALOOKUP bs' y with
      | none => exact this
      | some => trivial
  · rintro x ⟨hx,hb'⟩
    have hm : x ∉ bs.map Prod.fst := fun h => hb' (Aux.M8PartA.dom_bind.mpr (.inl h))
    rw [Aux.M8PartA.ren_delete hm]
    exact hu x ⟨Aux.M8PartA.dom_delete.mpr ⟨hx,hm⟩,fun h => hb' (Aux.M8PartA.dom_bind.mpr (.inr h))⟩
  · rintro x k ⟨hx,hk'⟩ hr'
    by_cases hm : x ∈ bs.map Prod.fst
    · rw [ri x hm] at hr'
      cases hr'
      exact bump_make_name (Nat.le_trans (hb _ hm) hk') rfl
    · rw [Aux.M8PartA.ren_delete hm] at hr'
      exact hk x k ⟨Aux.M8PartA.dom_delete.mpr ⟨hx,hm⟩,hk'⟩ hr'
  · intro k hk'
    rw [Aux.M8PartA.alook_append,Aux.M8PartA.alook_none.mpr ?_]
    · exact hkk k hk'
    · rw [nm]
      exact fun hm => bump_make_name (Nat.le_trans (hb _ hm) hk') rfl

/- HOL4: lift_scope R captures bound ren (n,ds,used) source global locals ∧
  EVERY (λname. bump name 0 ≤ n) names ∧ lift_state_fresh (n,ds,used) ∧
  choose_names bound names (n,ds,used) = (names',n1,ds1,used1) ⇒
  ∀mapped. MEM mapped names' ⇒ ALOOKUP locals mapped = NONE -/
theorem lift_scope_choose_names_locals : lift_scope R captures bound ren (n,ds,used) source global locals ∧
  EVERY (fun name => bump name 0 ≤ n) names ∧ lift_state_fresh (n,ds,used) ∧
  choose_names bound names (n,ds,used) = (names',n1,ds1,used1) →
  ∀ mapped, MEM mapped names' → ALOOKUP locals mapped = none := by
  rintro ⟨hs,hb,hf,hc⟩ y hy
  obtain ⟨_,_,_,_,_,_,hu,hl⟩ := choose_names_fresh _ _ _ _ _ _ _ _ _ ⟨hb,hf,hc⟩
  obtain ⟨x,_,⟨rfl,hbd⟩|⟨k,hk,rfl⟩⟩ := Aux.M8PartA.rel_right hl hy
  · exact Aux.M8PartA.scope_unused hs (hu _ hy) hbd
  · exact hs.2.2.2.2.2.2.2 _ hk

/- HOL4: lift_scope R captures bound ren st source global locals ∧
  emit_dec d st = st' ⇒
  lift_scope R captures bound ren st' source global locals -/
theorem lift_scope_emit_dec : lift_scope R captures bound ren st source global locals ∧
  emit_dec d st = st' →
  lift_scope R captures bound ren st' source global locals := by
  rintro ⟨h,rfl⟩
  exact h

/- HOL4: lift_scope R captures bound ren st source global locals ⇒
  lift_env_rel R captures ren source
    (global with v := nsBindList locals global.v) -/
theorem lift_scope_env_rel : lift_scope R captures bound ren st source global locals →
  lift_env_rel R captures ren source {global with v := nsBindList locals global.v} := by
  exact fun h => h.2.1

/- HOL4: FDOM captures' ⊆ FDOM captures ∧
  lift_scope R captures bound ren st source global locals ⇒
  lift_scope R captures' bound ren st source global locals -/
theorem lift_scope_domain_subset : SUBSET (FDOM captures') (FDOM captures) ∧
  lift_scope R captures bound ren st source global locals →
  lift_scope R captures' bound ren st source global locals := by
  rintro ⟨h,hw,⟨hc,hl,hs⟩,⟨hd,hm,hg⟩,hls,hb,hu,hn,hk⟩
  refine ⟨hw,⟨hc,hl,fun x hx => hs x (h x hx)⟩,⟨hd,hm,?_⟩,hls,
    fun x y ha => hb x y ⟨h x ha.1,ha.2⟩,fun x ha => hu x ⟨h x ha.1,ha.2⟩,
    fun x k ha => hn x k ⟨h x ha.1,ha.2⟩,hk⟩
  intro x hx
  apply hg
  by_cases he : COMPL (FDOM bound) x
  · simp only [FDOM,DRESTRICT,if_pos he] at hx ⊢
    exact h x hx
  · simp only [FDOM,DRESTRICT,if_neg he] at hx
    cases hx

/- HOL4: lift_env_rel R C ren env env' ∧ FDOM C' ⊆ FDOM C ∧
  (∀x. x ∈ FDOM C' ⇒ rename_var ren' (Short x) = rename_var ren (Short x)) ⇒
  lift_env_rel R C' ren' env env' -/
theorem lift_env_rel_subset {α : Type} (R : v → α → Prop) (C C' : Names)
    (ren ren' : Ren) (env : EnvV) (env' : sem_env α) :
  lift_env_rel R C ren env env' ∧ SUBSET (FDOM C') (FDOM C) ∧
  (∀ x, FDOM C' x → rename_var ren' (Short x) = rename_var ren (Short x)) →
  lift_env_rel R C' ren' env env' := by
  rintro ⟨hrel, hsub, heq⟩
  refine ⟨hrel.1, hrel.2.1, ?_⟩
  intro x hx
  rw [heq x hx]
  exact hrel.2.2 x (hsub x hx)

/- HOL4: FDOM (bind_all names bound) = set names ∪ FDOM bound -/
theorem bind_all_domain : FDOM (bind_all names bound) = UNION (LIST_TO_SET names) (FDOM bound) := by
  funext x
  apply propext
  change (FLOOKUP (bind_all names bound) x).isSome ↔ _
  rw [bind_all_lookup]
  by_cases hx : MEM x names <;> simp [hx, UNION, FDOM, FLOOKUP, LIST_TO_SET]

/- HOL4: lift_scope R (fdomsub captures arg) bound ren (n,ds,used) source global locals ∧
  arg ∉ FDOM bound ∧ R value value' ∧ ALOOKUP locals renamed = NONE ∧
  (∀name. name ∈ FDOM captures ∧ name ≠ arg ⇒
    rename_var ren (Short name) ≠ (Short renamed:(mlstring,mlstring) id)) ∧
  lift_renaming_wf (ren |+ (arg,renamed)) used' ∧
  FDOM used ⊆ FDOM used' ∧ renamed ∈ FDOM used' ∧ n ≤ n' ∧
  lift_state_fresh (n',ds',used') ⇒
  lift_scope R captures bound (ren |+ (arg,renamed)) (n',ds',used')
    [HOL4 proof text removed]
    (global with v := nsBind renamed value' global.v) locals -/
theorem lift_scope_rename_global_binding :
  lift_scope R (fdomsub captures arg) bound ren (n,ds,used) source global locals ∧
  ¬ FDOM bound arg ∧ R value value' ∧ ALOOKUP locals renamed = none ∧
  (∀ name, FDOM captures name ∧ name ≠ arg → rename_var ren (Short name) ≠ Short renamed) ∧
  lift_renaming_wf (FUPDATE ren (arg,renamed)) used' ∧ SUBSET (FDOM used) (FDOM used') ∧
  FDOM used' renamed ∧ n ≤ n' ∧ lift_state_fresh (n',ds',used') →
  lift_scope R captures bound (FUPDATE ren (arg,renamed)) (n',ds',used')
    {source with v := nsBind arg value source.v}
    {global with v := nsBind renamed value' global.v} locals := by
  rintro ⟨hs,hb,hr,hl,hn,hw,hsub,hu,hle,hf⟩
  have upd : ∀ x, x ≠ arg → rename_var (FUPDATE ren (arg,renamed)) (Short x) = (rename_var ren (Short x) : IdN) :=
    fun x h => rename_var_bind_other (Ne.symm h)
  have hs' : lift_scope R (delete_all [arg] captures) bound (FUPDATE ren (arg,renamed)) (n',ds',used') source global locals := by
    refine Aux.M8PartA.scope_move hs hw hsub hle ?_
    rintro x (hx|hx)
    · exact upd x (by simpa using (Aux.M8PartA.dom_delete (xs := [arg]).mp hx).2)
    · exact upd x (fun h => hb (h ▸ hx))
  refine Aux.M8PartA.scope_globals (bs := [(arg,value)]) (bs' := [(renamed,value')]) hs' ?_ ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp at hx
    exact hx ▸ hb
  · intro x hx
    simp at hx
    exact hx ▸ hu
  · rintro x y ⟨hx,hr'⟩
    simp only [List.map_cons,List.map_nil,List.mem_singleton]
    by_cases h : x = arg
    · subst x
      rw [rename_var_bind] at hr'
      cases hr'
      simp
    · rw [upd x h] at hr'
      exact iff_of_false h (fun he => hn x ⟨hx,h⟩ (he ▸ hr'))
  · rintro x y ⟨hx,hm,hr'⟩
    simp at hm
    subst x
    rw [rename_var_bind] at hr'
    cases hr'
    simpa [ALOOKUP,OPTREL] using hr
  · intro x hx
    simp at hx
    exact hx ▸ hl
  · rintro x k ⟨hx,hk⟩ he
    simp at hx
    rw [hx] at he
    have := hf k hk
    rw [← he] at this
    change (FLOOKUP used' renamed).isSome at hu
    simp [this] at hu

/- HOL4: lift_scope R captures bound ren (n,ds,used) source global locals ∧
  DISJOINT (FDOM captures) (set names) ∧ FDOM used ⊆ FDOM used' ∧
  set names ⊆ FDOM used' ∧ n ≤ n' ⇒
  lift_scope R captures (delete_all names bound) ren (n',ds',used') source global locals -/
theorem lift_scope_discard_reserved_bindings :
  lift_scope R captures bound ren (n,ds,used) source global locals ∧
  DISJOINT (FDOM captures) (LIST_TO_SET names) ∧ SUBSET (FDOM used) (FDOM used') ∧
  SUBSET (LIST_TO_SET names) (FDOM used') ∧ n ≤ n' →
  lift_scope R captures (delete_all names bound) ren (n',ds',used') source global locals := by
  rintro ⟨hs,hd,hu,hm,hn⟩
  have hs' := Aux.M8PartA.scope_move (ds' := ds') hs (lift_renaming_wf_used_subset ⟨hs.1,hu⟩) hu hn (fun _ _ => rfl)
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := hs'
  have nd : ∀ x, FDOM captures x → x ∉ names := fun x hx => Aux.M8PartA.disj hd hx
  refine ⟨h0,h1,⟨h2.1,h2.2.1,?_⟩,?_,?_,?_,h6,h7⟩
  · intro x hx
    obtain ⟨hx,hb⟩ := Aux.M8PartA.dom_restrict.mp hx
    exact h2.2.2 x (Aux.M8PartA.dom_restrict.mpr ⟨hx,fun h => hb (Aux.M8PartA.dom_delete.mpr ⟨h,nd x hx⟩)⟩)
  · intro x w hx
    rcases h3 x w hx with h|⟨z,hz,hr⟩
    · exact .inl h
    · by_cases h : z ∈ names
      · rcases Aux.M8PartA.rename_cases ⟨h0,hr⟩ with rfl|hd
        · exact .inl (hm _ h)
        · exact .inl hd
      · exact .inr ⟨z,Aux.M8PartA.dom_delete.mpr ⟨hz,h⟩,hr⟩
  · rintro x y ⟨hx,hb,hr⟩
    exact h4 x y ⟨hx,(Aux.M8PartA.dom_delete.mp hb).1,hr⟩
  · rintro x ⟨hx,hb⟩
    exact h5 x ⟨hx,fun h => hb (Aux.M8PartA.dom_delete.mpr ⟨h,nd x hx⟩)⟩

/- HOL4: lift_scope R (fdomsub captures arg) bound ren (n,ds,used) source global locals ∧
  R value value' ∧ bump arg 0 ≤ n ∧
  (∀name. name ∈ FDOM captures ∧ name ≠ arg ⇒
    rename_var ren (Short name) ≠ (Short arg:(mlstring,mlstring) id)) ⇒
  lift_scope R captures (bound |+ (arg,())) (fdomsub ren arg) (n,ds,used)
    (source with v := nsBind arg value source.v) global ((arg,value')::locals) -/
theorem lift_scope_bind :
  lift_scope R (fdomsub captures arg) bound ren (n,ds,used) source global locals ∧
  R value value' ∧ bump arg 0 ≤ n ∧
  (∀ name, FDOM captures name ∧ name ≠ arg → rename_var ren (Short name) ≠ Short arg) →
  lift_scope R captures (FUPDATE bound (arg,())) (fdomsub ren arg) (n,ds,used)
    {source with v := nsBind arg value source.v} global ((arg,value')::locals) := by
  rintro ⟨hs,hr,hb,hn⟩
  refine Aux.M8PartA.scope_locals (bs := [(arg,value)]) (bs' := [(arg,value')]) hs ⟨⟨rfl,hr⟩,trivial⟩ ?_ ?_
  · intro x hx
    simp at hx
    exact hx ▸ hb
  · rintro x y ⟨hx,hm,hy⟩
    simp at hm hy
    subst y
    exact hn x ⟨hx,hm⟩

/- HOL4: lift_scope R (delete_all names captures) bound ren (n,ds,used) source global locals ∧
  MAP FST bindings = names ∧
  LIST_REL (λ(x,v) (y,w). x = y ∧ R v w) bindings bindings' ∧
  EVERY (λname. bump name 0 ≤ n) names ∧
  (∀name binding. name ∈ FDOM captures ∧ ¬MEM name names ∧ MEM binding names ⇒
    rename_var ren (Short name) ≠ (Short binding:(mlstring,mlstring) id)) ⇒
  lift_scope R captures (bind_all names bound) (delete_all names ren) (n,ds,used)
    (source with v := nsBindList bindings source.v) global (bindings' ++ locals) -/
theorem lift_scope_bindings {α : Type} (R : v → α → Prop) (names : List varN)
    (captures bound : Names) (ren : Ren) (n : Nat) (ds : List dec) (used : Names)
    (bindings : List (varN × v)) (bindings' : List (varN × α))
    (source : EnvV) (global : sem_env α) (locals : List (varN × α)) :
  lift_scope R (delete_all names captures) bound ren (n,ds,used) source global locals ∧
  MAP Prod.fst bindings = names ∧
  LIST_REL (fun x y => x.1 = y.1 ∧ R x.2 y.2) bindings bindings' ∧
  EVERY (fun name => bump name 0 ≤ n) names ∧
  (∀ name binding, FDOM captures name ∧ ¬ MEM name names ∧ MEM binding names →
    rename_var ren (Short name) ≠ Short binding) →
  lift_scope R captures (bind_all names bound) (delete_all names ren) (n,ds,used)
    {source with v := nsBindList bindings source.v} global (bindings' ++ locals) := by
  rintro ⟨hs,rfl,hr,hb,hn⟩
  exact Aux.M8PartA.scope_locals hs hr ((Aux.PartB_EVERY_iff _ _).mp hb) hn

/- HOL4: lift_scope R captures bound ren st source global locals ∧
  maps_disjoint captures bound ⇒
  lift_scope R captures bound ren st source global [] -/
theorem lift_scope_closed : lift_scope R captures bound ren st source global locals ∧
  maps_disjoint captures bound →
  lift_scope R captures bound ren st source global [] := by
  rintro ⟨⟨hw,_,hg,_,_,hu,hn,_⟩,hd⟩
  have hm : ∀ x, FDOM captures x → ¬FDOM bound x := by
    intro x hx hb
    have he := congrFun (maps_disjoint_domains.mp hd) x
    exact (show False from Eq.mp he ⟨hx,hb⟩)
  refine ⟨hw,⟨hg.1,hg.2.1,?_⟩,hg,by simp,?_,hu,hn,fun _ _ => rfl⟩
  · intro x hx
    apply hg.2.2
    have he : COMPL (FDOM bound) x := hm x hx
    simpa only [FDOM,DRESTRICT,if_pos he] using hx
  · rintro x y ⟨hx,hb,_⟩
    exact False.elim (hm x hx hb)

/- HOL4: lift_scope R captures bound ren (n,ds,used) source global locals ⇒
  ∀name renamed. name ∈ FDOM captures ∧
    [HOL4 proof text removed]
    renamed ∈ FDOM used ∨ IS_SOME (ALOOKUP locals renamed) -/
theorem lift_scope_captures_protected : lift_scope R captures bound ren (n,ds,used) source global locals →
  ∀ name renamed, name ∈ FDOM captures ∧
    rename_var ren (Short name) = (Short renamed: IdN) →
    renamed ∈ FDOM used ∨ IS_SOME (ALOOKUP locals renamed) := by
  rintro ⟨_,_,_,_,hl,hg,_⟩ x y ⟨hx,hr⟩
  by_cases hb : FDOM bound x
  · exact Or.inr (hl _ _ ⟨hx,hb,hr⟩)
  · obtain ⟨z,hz,hu⟩ := hg _ ⟨hx,hb⟩
    rw [hr] at hz
    cases hz
    exact Or.inl hu

/- HOL4: lift_scope R captures bound ren (n,ds,used) source initial locals ∧
  lift_state_decs_avoid (n,ds,used) (n1,ds1,used1) ∧
  lift_global_decs (REVERSE ds) base initial ∧
  lift_global_decs (REVERSE ds1) base final ∧
  exp_free_names e ⊆ lift_renamed_names ren (FDOM captures) ∪ FDOM used ⇒
  ∀id. (∀name. id = Short name ⇒ name ∈ exp_free_names e) ⇒
    [HOL4 proof text removed]
      nsLookup (nsBindList locals initial.v) id -/
theorem lift_scope_compiled_lookup (R : VR) (captures bound : Names) (ren : Ren)
    (n n1 : Nat) (ds ds1 : List dec) (used used1 : Names)
    (source initial final base : EnvV) (locals : List (varN × v)) (e : exp) :
  lift_scope R captures bound ren (n,ds,used) source initial locals ∧
  lift_state_decs_avoid (n,ds,used) (n1,ds1,used1) ∧
  lift_global_decs (REVERSE ds) base initial ∧ lift_global_decs (REVERSE ds1) base final ∧
  SUBSET (exp_free_names e) (UNION (lift_renamed_names ren (FDOM captures)) (FDOM used)) →
  ∀ i, (∀ name, i = Short name → exp_free_names e name) →
    nsLookup (nsBindList locals final.v) i = nsLookup (nsBindList locals initial.v) i := by
  rintro ⟨hs,hd,hi,hf,he⟩ i h
  apply lift_state_decs_avoid_lookup ⟨hd,hi,hf,?_⟩
  intro y hy
  rcases he _ (h y hy) with ⟨x,hx,hr⟩|hu
  · exact lift_scope_captures_protected hs x y ⟨hx,hr⟩
  · exact .inl hu

/- HOL4: lift_scope R captures bound ren (n,ds,used) source initial locals ∧
  lift_state_decs_avoid (n,ds,used) (n1,ds1,used1) ∧
  lift_global_decs (REVERSE ds) base initial ∧
  lift_global_decs (REVERSE ds1) base final ⇒
  lift_scope R captures bound ren (n1,ds1,used1) source final locals -/
theorem lift_scope_decs_avoid : lift_scope R captures bound ren (n,ds,used) source initial locals ∧
  lift_state_extends (n,ds,used) (n1,ds1,used1) ∧
  lift_state_decs_avoid (n,ds,used) (n1,ds1,used1) ∧
  lift_global_decs (REVERSE ds) base initial ∧
  lift_global_decs (REVERSE ds1) base final →
  lift_scope R captures bound ren (n1,ds1,used1) source final locals := by
  rintro ⟨hs,⟨hle,hd,_⟩,ha,hi,hf⟩
  have hp := lift_scope_captures_protected hs
  rcases hs with ⟨⟨hw,hj⟩,he,hg,hl,hb,hu,hn,hk⟩
  refine ⟨⟨fun x y h => hd y (hw _ _ h),hj⟩,
    lift_state_decs_avoid_env_rel ⟨ha,hi,hf,he,hp⟩,?_,?_,hb,?_,?_,?_⟩
  · apply lift_state_decs_avoid_env_rel (locals := []) ⟨ha,hi,hf,hg,?_⟩
    rintro x y ⟨hx,hr⟩
    simp only [FDOM,DRESTRICT,COMPL] at hx
    split at hx
    · rename_i h
      obtain ⟨z,hz,hz'⟩ := hu x ⟨hx,h⟩
      rw [hr] at hz
      cases hz
      exact .inl hz'
    · cases hx
  · exact fun x w h => (hl x w h).imp (hd x) id
  · intro x h
    obtain ⟨y,hy,hz⟩ := hu _ h
    exact ⟨y,hy,hd _ hz⟩
  · exact fun x k h => hn x k ⟨h.1,Nat.le_trans hle h.2⟩
  · exact fun k h => hk k (Nat.le_trans hle h)

/- HOL4: lift_scope R captures bound ren (n,ds,used) source global locals ∧
  MEM (name,value) locals ⇒ name ∈ FDOM used ∨ name ∈ FDOM bound -/
theorem lift_scope_local_names : lift_scope R captures bound ren (n,ds,used) source global locals ∧
  MEM (name,value) locals → name ∈ FDOM used ∨ name ∈ FDOM bound := by
  rintro ⟨⟨hw,_,_,hl,_⟩,hm⟩
  rcases hl _ _ hm with hd|⟨z,hz,hr⟩
  · exact Or.inl hd
  · rcases rename_var_used_or_original ⟨hw,hr⟩ with rfl|hd
    · exact Or.inr hz
    · exact Or.inl hd

/- HOL4: lift_scope R captures bound ren (n,ds,used) source global locals ∧
  choose_name bound name (n,ds,used) = (renamed,st) ⇒
  ALOOKUP locals renamed = NONE ∧
  (∀original. original ∈ FDOM captures ∧ original ≠ name ⇒
    rename_var ren (Short original) ≠ (Short renamed:(mlstring,mlstring) id)) -/
theorem lift_scope_choose_name : lift_scope R captures bound ren (n,ds,used) source global locals ∧
  choose_name bound name (n,ds,used) = (renamed,st) →
  ALOOKUP locals renamed = none ∧
  (∀ original, original ∈ FDOM captures ∧ original ≠ name →
    rename_var ren (Short original) ≠ (Short renamed: IdN)) := by
  rintro ⟨hs,h⟩
  simp only [choose_name] at h
  split at h
  · rename_i hp
    cases h
    refine ⟨Aux.M8PartA.scope_unused hs hp.1 hp.2,?_⟩
    rintro x ⟨hx,hne⟩ hr
    rcases Aux.M8PartA.rename_cases ⟨hs.1,hr⟩ with rfl|hu
    · exact hne rfl
    · change (FLOOKUP used _).isSome at hu
      simp [hp.1] at hu
  · cases h
    exact ⟨hs.2.2.2.2.2.2.2 n (Nat.le_refl _),fun x h => hs.2.2.2.2.2.2.1 x n ⟨h.1,Nat.le_refl _⟩⟩

/- HOL4: annotate_exp [] body = (tree,limit,captures) ∧
  source_dce$no_Open body ∧ check_exp_constructors source.c body ∧
  bump arg 0 ≤ n ∧ limit ≤ n ∧ lift_state_fresh (n,ds,used) ∧
  lift_function_body bound ren (n,ds,used) arg tree = (body',n1,ds1,used1) ∧
  lift_global_decs (REVERSE ds) base initial ∧
  lift_global_decs (REVERSE ds1) base final ∧
  lift_scope R (fdomsub captures arg) bound ren (n,ds,used) source initial locals ∧
  (∀name renamed. FLOOKUP ren name = SOME renamed ∧ renamed ≠ name ⇒
    ∀original. original ∈ exp_names body ∨ original = arg ⇒ renamed ≠ original) ⇒
  lift_function_certificate R source arg body
    (final with v := nsBindList locals final.v) body' -/
theorem lift_scope_function_certificate : annotate_exp [] body = (tree,limit,captures) ∧ source_dce.no_Open body ∧
  check_exp_constructors source.c body ∧ bump arg 0 ≤ n ∧ limit ≤ n ∧ lift_state_fresh (n,ds,used) ∧
  lift_function_body bound ren (n,ds,used) arg tree = (body',n1,ds1,used1) ∧
  lift_global_decs (REVERSE ds) base initial ∧ lift_global_decs (REVERSE ds1) base final ∧
  lift_scope R (fdomsub captures arg) bound ren (n,ds,used) source initial locals ∧
  (∀ name renamed, FLOOKUP ren name = some renamed ∧ renamed ≠ name →
    ∀ original, original ∈ exp_names body ∨ original = arg → renamed ≠ original) →
  lift_function_certificate R source arg body {final with v := nsBindList locals final.v} body' := by
  rintro ⟨ha,ho,hc,hb,hl,hf,hb',hg,hg',hs,hr⟩
  have hc' : final.c = source.c := (lift_global_decs_constructors _ _ _ hg').trans
    ((lift_global_decs_constructors _ _ _ hg).symm.trans hs.2.1.1.symm)
  exact ⟨tree,limit,captures,bound,ren,n,ds,used,n1,ds1,used1,base,initial,final,locals,ha,ho,hc,hb,hl,hf,hb',hg,hg',
    rfl,fun _ _ => rfl,
    lift_function_body_constructors ⟨hb',annotate_constructors.1 _ _ _ _ _ _ ⟨ha,by rw [hc']; exact hc⟩⟩,hs,hr⟩

/- HOL4: ALL_DISTINCT (MAP FST bindings) ⇒
  EVERY (λ(original,mapped).
    rename_var (ren |++ bindings) (Short original) = (Short mapped:(mlstring,mlstring) id))
    bindings -/
theorem rename_var_updates_distinct : ALL_DISTINCT (MAP Prod.fst bindings) →
  EVERY (fun (original,mapped) =>
    rename_var (FUPDATE_LIST ren bindings) (Short original) = (Short mapped: IdN))
    bindings := by
  induction bindings generalizing ren with
  | nil => simp [EVERY]
  | cons b bs ih =>
    rcases b with ⟨a,z⟩
    simp only [MAP,List.map_cons,ALL_DISTINCT,EVERY]
    rintro ⟨hn,hd⟩
    exact ⟨(rename_var_updates_other bs (FUPDATE ren (a,z)) a hn).trans rename_var_bind,
      ih (ren := FUPDATE ren (a,z)) hd⟩

/- HOL4: lift_scope R captures bound ren (n,ds,used) source global locals ∧
  lift_renaming_wf ren' used ∧
  (∀name. name ∈ FDOM captures ∨ name ∈ FDOM bound ⇒
    rename_var ren' (Short name) = (rename_var ren (Short name):(mlstring,mlstring) id)) ⇒
  lift_scope R captures bound ren' (n,ds,used) source global locals -/
theorem lift_scope_renaming_cong : lift_scope R captures bound ren (n,ds,used) source global locals ∧
  lift_renaming_wf ren' used ∧
  (∀ name, name ∈ FDOM captures ∨ name ∈ FDOM bound →
    rename_var ren' (Short name) = (rename_var ren (Short name): IdN)) →
  lift_scope R captures bound ren' (n,ds,used) source global locals := by
  rintro ⟨⟨_,⟨hc,hl,hs⟩,⟨hd,hm,hg⟩,hls,hb,hu,hn,hk⟩,hw,he⟩
  refine ⟨hw,⟨hc,hl,?_⟩,⟨hd,hm,?_⟩,?_,?_,?_,?_,hk⟩
  · intro x hx
    rw [he _ (.inl hx)]
    exact hs x hx
  · intro x hx
    have hf : FDOM captures x := by
      simp only [FDOM,DRESTRICT] at hx ⊢
      split at hx
      · exact hx
      · cases hx
    rw [he _ (.inl hf)]
    exact hg x hx
  · intro x w hx
    rcases hls x w hx with h|⟨z,hz,hr⟩
    · exact .inl h
    · exact .inr ⟨z,hz,(he _ (.inr hz)).trans hr⟩
  · rintro x y ⟨hx,hf,hr⟩
    rw [he _ (.inl hx)] at hr
    exact hb _ _ ⟨hx,hf,hr⟩
  · rintro x ⟨hx,hf⟩
    rw [he _ (.inl hx)]
    exact hu _ ⟨hx,hf⟩
  · rintro x k ⟨hx,hf⟩
    rw [he _ (.inl hx)]
    exact hn _ _ ⟨hx,hf⟩

/- HOL4: lift_scope R captures bound ren st source global locals ∧
  DISJOINT (FDOM captures) (set names) ⇒
  lift_scope R captures bound (delete_all names ren) st source global locals -/
theorem lift_scope_delete_renaming : lift_scope R captures bound ren st source global locals ∧
  DISJOINT (FDOM captures) (LIST_TO_SET names) →
  lift_scope R captures bound (delete_all names ren) st source global locals := by
  rintro ⟨⟨h0,h1,h2,h3,h4,h5,h6,h7⟩,hd⟩
  have ro : ∀ x, FDOM captures x → rename_var (delete_all names ren) (Short x) = (rename_var ren (Short x) : IdN) :=
    fun x hx => Aux.M8PartA.ren_delete (Aux.M8PartA.disj hd hx)
  refine ⟨lift_renaming_wf_delete_all h0,⟨h1.1,h1.2.1,?_⟩,⟨h2.1,h2.2.1,?_⟩,?_,?_,?_,?_,h7⟩
  · intro x hx
    rw [ro x hx]
    exact h1.2.2 x hx
  · intro x hx
    rw [ro x (Aux.M8PartA.dom_restrict.mp hx).1]
    exact h2.2.2 x hx
  · intro x w hx
    rcases h3 x w hx with h|⟨z,hz,hr⟩
    · exact .inl h
    · by_cases h : z ∈ names
      · rcases Aux.M8PartA.rename_cases ⟨h0,hr⟩ with rfl|hd
        · exact .inr ⟨z,hz,by rw [rename_var_delete_all,if_pos h]⟩
        · exact .inl hd
      · exact .inr ⟨z,hz,(Aux.M8PartA.ren_delete h).trans hr⟩
  · rintro x y ⟨hx,hb,hr⟩
    rw [ro x hx] at hr
    exact h4 x y ⟨hx,hb,hr⟩
  · rintro x ⟨hx,hb⟩
    rw [ro x hx]
    exact h5 x ⟨hx,hb⟩
  · rintro x k ⟨hx,hb⟩
    rw [ro x hx]
    exact h6 x k ⟨hx,hb⟩

/- HOL4: lift_env_rel R C ren env (env' with v := nsBindList locals env'.v) ∧
  (∀name. name ∈ FDOM fvs ∧ ¬MEM name (MAP FST bindings) ⇒ name ∈ FDOM C) ∧
  (∀name. MEM name (MAP FST bindings') ⇒ ALOOKUP locals name = NONE) ∧
  (∀name mapped. name ∈ FDOM fvs ∧
    rename_var ren (Short name) = (Short mapped:(mlstring,mlstring) id) ⇒
    (MEM name (MAP FST bindings) ⇔ MEM mapped (MAP FST bindings')) ∧
    (MEM name (MAP FST bindings) ⇒
      OPTREL R (ALOOKUP bindings name) (ALOOKUP bindings' mapped))) ⇒
  lift_env_rel R fvs ren (env with v := nsBindList bindings env.v)
    (env' with v := nsBindList locals (nsBindList bindings' env'.v)) -/
theorem lift_env_rel_renamed_bindings {α : Type} (R : v → α → Prop)
    (C : fmap varN Unit) (env : sem_env v) (env' : sem_env α)
    (bindings : List (varN × v)) (bindings' : List (varN × α))
    (locals : List (varN × α)) :
  lift_env_rel R C ren env {env' with v := nsBindList locals env'.v} ∧
  (∀ name, FDOM fvs name ∧ ¬ name ∈ (bindings.map Prod.fst) → FDOM C name) ∧
  (∀ name, name ∈ (bindings'.map Prod.fst) → ALOOKUP locals name = none) ∧
  (∀ name mapped, FDOM fvs name ∧ rename_var ren (Short name) = (Short mapped : IdN) →
    (name ∈ bindings.map Prod.fst ↔ mapped ∈ bindings'.map Prod.fst) ∧
    (name ∈ bindings.map Prod.fst → OPTREL R (ALOOKUP bindings name) (ALOOKUP bindings' mapped))) →
  lift_env_rel R fvs ren {env with v := nsBindList bindings env.v}
    {env' with v := nsBindList locals (nsBindList bindings' env'.v)} := by
  rintro ⟨h1,h2,h3,h4⟩
  exact Aux.M8PartA.renamed_rel h1 h2 h3 h4

/- HOL4: lift_scope R (delete_all names captures) bound ren (n,ds,used) source global locals ∧
  MAP FST bindings = names ∧ MAP FST bindings' = names' ∧
  DISJOINT (set names) (FDOM bound) ∧ set names' ⊆ FDOM used ∧
  (∀name mapped. name ∈ FDOM captures ∧
    rename_var ren (Short name) = (Short mapped:(mlstring,mlstring) id) ⇒
    (MEM name names ⇔ MEM mapped names')) ∧
  (∀name mapped. name ∈ FDOM captures ∧ MEM name names ∧
    rename_var ren (Short name) = (Short mapped:(mlstring,mlstring) id) ⇒
    OPTREL R (ALOOKUP bindings name) (ALOOKUP bindings' mapped)) ∧
  (∀name. MEM name names' ⇒ ALOOKUP locals name = NONE) ∧
  (∀name k. MEM name names' ∧ n ≤ k ⇒ name ≠ make_name k) ⇒
  lift_scope R captures bound ren (n,ds,used)
    (source with v := nsBindList bindings source.v)
    (global with v := nsBindList bindings' global.v) locals -/
theorem lift_scope_renamed_global_bindings : lift_scope R (delete_all names captures) bound ren (n,ds,used) source global locals ∧
  bindings.map Prod.fst = names ∧ bindings'.map Prod.fst = names' ∧ DISJOINT (LIST_TO_SET names) (FDOM bound) ∧
  SUBSET (LIST_TO_SET names') (FDOM used) ∧
  (∀ name mapped, FDOM captures name ∧ rename_var ren (Short name) = (Short mapped : IdN) →
    (name ∈ names ↔ mapped ∈ names')) ∧
  (∀ name mapped, FDOM captures name ∧ name ∈ names ∧ rename_var ren (Short name) = (Short mapped : IdN) →
    OPTREL R (ALOOKUP bindings name) (ALOOKUP bindings' mapped)) ∧
  (∀ name, name ∈ names' → ALOOKUP locals name = none) ∧
  (∀ name k, name ∈ names' ∧ n ≤ k → name ≠ make_name k) →
  lift_scope R captures bound ren (n,ds,used) {source with v := nsBindList bindings source.v}
    {global with v := nsBindList bindings' global.v} locals := by
  rintro ⟨hs,rfl,rfl,hd,hu,hi,ho,hl,hk⟩
  exact Aux.M8PartA.scope_globals hs (fun x hx => Aux.M8PartA.disj hd hx) hu hi ho hl hk

theorem _root_.Aux.M8PartA.zip_eq {α β : Type} (xs : List α) (ys : List β) : List.zip xs ys = ZIP (xs,ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [ZIP]
  | cons x xs ih => cases ys <;> simp [ZIP,ih]

/- HOL4: annotate_funs [] funs = (trees,limit,captures) ∧
  EVERY (λ(f,x,e). source_dce$no_Open e ∧ check_exp_constructors source.c e) funs ∧
  ALL_DISTINCT (MAP FST funs) ∧ ALL_DISTINCT (MAP FST funs') ∧
  LIST_REL (λname renamed.
    rename_var ren (Short name) = (Short renamed:(mlstring,mlstring) id))
    (MAP FST funs) (MAP FST funs') ∧
  limit ≤ n ∧ lift_state_fresh (n,ds,used) ∧
  lift_funs (bind_all (MAP FST funs) bound) ren (n,ds,used)
    (ZIP (MAP FST funs',MAP (FST o SND) funs)) trees = (funs',n1,ds1,used1) ∧
  lift_global_decs (REVERSE ds) base initial ∧
  lift_global_decs (REVERSE ds1) base final ∧
  lift_scope R (delete_all (MAP FST funs) captures) bound ren (n,ds,used)
    source initial locals ∧
  (∀name renamed. name ∈ FDOM captures ∧
    [HOL4 proof text removed]
    (MEM name (MAP FST funs) ⇔ MEM renamed (MAP FST funs'))) ∧
  (∀name k. MEM name (MAP FST funs') ∧ n ≤ k ⇒ name ≠ make_name k) ∧
  (∀name renamed. FLOOKUP ren name = SOME renamed ∧ renamed ≠ name ⇒
    ∀original. original ∈ exp_names_funs funs ⇒ renamed ≠ original) ⇒
  lift_rec_certificate R source funs
    (final with v := nsBindList locals final.v) funs' ren -/
theorem lift_scope_rec_certificate : annotate_funs [] funs = (trees,limit,captures) ∧
  EVERY (fun x => source_dce.no_Open x.2.2 ∧ check_exp_constructors source.c x.2.2) funs ∧
  ALL_DISTINCT (funs.map Prod.fst) ∧ ALL_DISTINCT (funs'.map Prod.fst) ∧
  LIST_REL (fun name renamed => rename_var ren (Short name) = (Short renamed : IdN)) (funs.map Prod.fst) (funs'.map Prod.fst) ∧
  limit ≤ n ∧ lift_state_fresh (n,ds,used) ∧
  lift_funs (bind_all (funs.map Prod.fst) bound) ren (n,ds,used)
    (List.zip (funs'.map Prod.fst) (funs.map (fun x => x.2.1))) trees = (funs',n1,ds1,used1) ∧
  lift_global_decs (REVERSE ds) base initial ∧ lift_global_decs (REVERSE ds1) base final ∧
  lift_scope R (delete_all (funs.map Prod.fst) captures) bound ren (n,ds,used) source initial locals ∧
  (∀ name renamed, FDOM captures name ∧ rename_var ren (Short name) = (Short renamed : IdN) →
    (name ∈ funs.map Prod.fst ↔ renamed ∈ funs'.map Prod.fst)) ∧
  (∀ name k, name ∈ funs'.map Prod.fst ∧ n ≤ k → name ≠ make_name k) ∧
  (∀ name renamed, FLOOKUP ren name = some renamed ∧ renamed ≠ name →
    ∀ original, original ∈ exp_names_funs funs → renamed ≠ original) →
  lift_rec_certificate R source funs {final with v := nsBindList locals final.v} funs' ren := by
  rintro ⟨ha,ho,hd,hd',hn,hl,hf,hfs,hg,hg',hs,hm,hk,hr⟩
  have hc' : final.c = source.c := (lift_global_decs_constructors _ _ _ hg').trans
    ((lift_global_decs_constructors _ _ _ hg).symm.trans hs.2.1.1.symm)
  rw [Aux.M8PartA.zip_eq] at hfs
  refine ⟨trees,limit,captures,bound,n,ds,used,n1,ds1,used1,base,initial,final,locals,ha,ho,hd,hd',hn,hl,hf,hfs,hg,hg',
    rfl,fun _ _ => rfl,?_,hs,hm,?_,hr⟩
  · exact lift_exp_constructors.2.2.2.2 _ _ _ _ _ _ _ _ ⟨hfs,annotate_constructors.2.2.2 _ _ _ _ _ _
      ⟨ha,Aux.M8PartA.every_mono (fun z hz => by rw [hc']; exact hz.2) ho⟩⟩
  · rintro x k ⟨hx,hk'⟩ hr'
    by_cases h : x ∈ funs.map Prod.fst
    · exact hk _ k ⟨(hm _ _ ⟨hx,hr'⟩).mp h,hk'⟩ rfl
    · exact hs.2.2.2.2.2.2.1 x k ⟨Aux.M8PartA.dom_delete.mpr ⟨hx,h⟩,hk'⟩ hr'

/- HOL4: lift_eval_refinement R D success_rel source target ∧
  SND source ≠ Rerr (Rabort Rtype_error) ⇒
  lift_eval_result_rel R D success_rel source target -/
theorem lift_eval_refinement_nonfailure : lift_eval_refinement R D success_rel source target ∧
  Prod.snd source ≠ Rerr (Rabort Rtype_error) →
  lift_eval_result_rel R D success_rel source target := by
  exact fun h => Or.resolve_left h.1 h.2

theorem _root_.Aux.M8PartA.rel_rev {α β : Type} {R : α → β → Prop} : ∀ {xs : List α} {ys : List β},
    LIST_REL R xs ys → LIST_REL R (REVERSE xs) (REVERSE ys)
  | [],[],_ => trivial
  | [],_::_,h => h.elim
  | _::_,[],h => h.elim
  | x::xs,y::ys,h => by
    simp only [REVERSE,List.reverse_cons]
    exact Aux.LIST_REL_append R _ _ _ _ (Aux.M8PartA.rel_rev h.2) ⟨h.1,trivial⟩

theorem _root_.Aux.M8PartA.outcome {φ α β : Type} {R : VR} {D : DR} {f : α → β → Prop}
    {a : evalSem.state φ × result α v} {b : evalSem.state φ × result β v}
    (h : lift_eval_result_rel R D f a b) :
    ∃ t r u q, a = (t,r) ∧ b = (u,q) ∧ lift_state_rel R D t u ∧
      ((∃ x y, r = Rval x ∧ q = Rval y ∧ f x y) ∨
       (∃ x y, r = Rerr (Rraise x) ∧ q = Rerr (Rraise y) ∧ R x y) ∨
       (∃ x, r = Rerr (Rabort x) ∧ q = Rerr (Rabort x))) :=
  ⟨a.1,a.2,b.1,b.2,rfl,rfl,h.1,lift_result_rel_cases.mp h.2⟩

/- HOL4: op ≠ Opapp ∧ op ≠ ThunkOp ForceThunk ∧ op ≠ Eval ∧ op ≠ PtrEq ∧
  lift_state_rel (lift_value_rel C E) D (s:'ffi evalSem$state) s' ∧
  lift_eval_result_rel (lift_value_rel C E) D (LIST_REL (lift_value_rel C E))
    (evaluate s env (REVERSE es)) (evaluate s' env' (REVERSE es')) ⇒
  lift_eval_refinement (lift_value_rel C E) D (LIST_REL (lift_value_rel C E))
    (evaluate s env [App op es]) (evaluate s' env' [App op es']) -/
theorem lift_evaluate_simple {φ : Type} (C : VR) (E : EnvV → EnvV → Prop) (D : DR)
    (s s' : evalSem.state φ) (env env' : sem_env v) (op : ast.op) (es es' : List exp) : op ≠ Opapp ∧ op ≠ ThunkOp ForceThunk ∧ op ≠ Eval ∧ op ≠ PtrEq ∧
  lift_state_rel (lift_value_rel C E) D s s' ∧
  lift_eval_result_rel (lift_value_rel C E) D (LIST_REL (lift_value_rel C E))
    (evaluate s env (REVERSE es)) (evaluate s' env' (REVERSE es')) →
  lift_eval_refinement (lift_value_rel C E) D (LIST_REL (lift_value_rel C E))
    (evaluate s env [App op es]) (evaluate s' env' [App op es']) := by
  rintro ⟨h1,h2,h3,h4,_,h⟩
  haveI : Nonempty φ := ⟨s.ffi.ffi_state⟩
  obtain ⟨t,r,u,q,he,hf,hs,hh⟩ := Aux.M8PartA.outcome h
  rw [evaluate,evaluate,(evalSem.fix_clock_evaluate s _ _ []).1,
    (evalSem.fix_clock_evaluate s' _ _ []).1,he,hf]
  rcases hh with ⟨xs,ys,rfl,rfl,hl⟩|⟨x,y,rfl,rfl,hr⟩|⟨a,rfl,rfl⟩
  · dsimp only
    rw [if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h1,if_neg h2,if_neg h3,if_neg h4]
    cases hd : do_app (t.refs,t.ffi) op (REVERSE xs) with
    | none => exact .inl rfl
    | some p =>
      obtain ⟨⟨refs1,ffi1⟩,r⟩ := p
      obtain ⟨hc,hffi,ho,hn,hx,hD,hrefs⟩ := hs
      obtain ⟨refs2,r2,hd2,hr1,hr2⟩ := shape_val_rel_do_app _ _ _ _ _ _ _ _ _ _
        ⟨lift_value_rel_shape C E,hrefs,Aux.M8PartA.rel_rev hl,hd⟩
      rw [← hffi,hd2]
      refine .inr ⟨⟨hc,rfl,ho,hn,hx,hD,hr1⟩,?_⟩
      rcases r with x|(x|x) <;> rcases r2 with y|(y|y) <;>
        simp_all [result_rel,exc_rel,evaluate.list_result,lift_result_rel,LIST_REL]
  · exact .inr ⟨hs,hr⟩
  · exact .inr ⟨hs,rfl⟩

/- HOL4: lift_eval_result_rel (lift_value_rel C E) D (LIST_REL (lift_value_rel C E))
    (evaluate (s:'ffi evalSem$state) env (REVERSE es))
    (evaluate s' env' (REVERSE es')) ⇒
  lift_eval_refinement (lift_value_rel C E) D (LIST_REL (lift_value_rel C E))
    (evaluate s env [App PtrEq es]) (evaluate s' env' [App PtrEq es']) -/
theorem lift_evaluate_ptr_eq {φ : Type} (C : VR) (E : EnvV → EnvV → Prop) (D : DR)
    (s s' : evalSem.state φ) (env env' : sem_env v) (es es' : List exp) : lift_eval_result_rel (lift_value_rel C E) D (LIST_REL (lift_value_rel C E))
    (evaluate s env (REVERSE es)) (evaluate s' env' (REVERSE es')) →
  lift_eval_refinement (lift_value_rel C E) D (LIST_REL (lift_value_rel C E))
    (evaluate s env [App PtrEq es]) (evaluate s' env' [App PtrEq es']) := by
  intro h
  haveI : Nonempty φ := ⟨s.ffi.ffi_state⟩
  obtain ⟨t,r,u,q,he,hf,hs,hh⟩ := Aux.M8PartA.outcome h
  rw [evaluate,evaluate,(evalSem.fix_clock_evaluate s _ _ []).1,
    (evalSem.fix_clock_evaluate s' _ _ []).1,he,hf]
  rcases hh with ⟨xs,ys,rfl,rfl,hl⟩|⟨x,y,rfl,rfl,hr⟩|⟨a,rfl,rfl⟩
  · simp only [reduceCtorEq,if_false,if_true]
    have hv := Aux.M8PartA.rel_rev hl
    generalize REVERSE xs = vs at *
    generalize REVERSE ys = ws at *
    rcases vs with _|⟨a,_|⟨b,_|⟨c,vs⟩⟩⟩
    · exact .inl rfl
    · exact .inl rfl
    · rcases ws with _|⟨a',_|⟨b',_|⟨c',ws⟩⟩⟩ <;> simp only [LIST_REL,and_false] at hv
      have hd := Aux.form_do_eq (Aux.form_shape (lift_value_rel_shape C E))
        (Aux.form_shape (lift_value_rel_shape C E)) _ _ _ _ hv.1 hv.2.1
      dsimp only
      rw [hd]
      cases do_eq a b with
      | Eq_type_error => exact .inl rfl
      | Eq_val p =>
        obtain ⟨hc,hffi,ho,hn,hx,hD,hrefs⟩ := hs
        dsimp only
        rw [← ho]
        refine .inr ⟨⟨hc,hffi,rfl,hn,hx,hD,hrefs⟩,?_,trivial⟩
        unfold Boolv
        split
        · exact (lift_value_rel_cases_l.2.2.1 _ _ _ _ _).mpr ⟨[],rfl,trivial⟩
        · exact (lift_value_rel_cases_l.2.2.1 _ _ _ _ _).mpr ⟨[],rfl,trivial⟩
    · exact .inl rfl
  · exact .inr ⟨hs,hr⟩
  · exact .inr ⟨hs,rfl⟩

/- HOL4: lift_eval_refinement R D (LIST_REL R)
    (evaluate (s:'ffi evalSem$state) env xs)
    (evaluate s' env' xs') ∧
  (∀(t:'ffi evalSem$state) t'.
    t.clock ≤ s.clock ∧ lift_state_rel R D t t' ⇒
    lift_eval_refinement R D (LIST_REL R)
      (evaluate t env ys) (evaluate t' env' ys')) ⇒
  lift_eval_refinement R D (LIST_REL R)
    (evaluate s env (xs ++ ys)) (evaluate s' env' (xs' ++ ys')) -/
theorem lift_evaluate_append_refinement {φ : Type} (R : VR) (D : DR)
    (s s' : evalSem.state φ) (env env' : sem_env v) (xs xs' ys ys' : List exp) : lift_eval_refinement R D (LIST_REL R)
    (evaluate s env xs) (evaluate s' env' xs') ∧
  (∀ (t t' : evalSem.state φ), t.clock ≤ s.clock ∧ lift_state_rel R D t t' →
    lift_eval_refinement R D (LIST_REL R) (evaluate t env ys) (evaluate t' env' ys')) →
  lift_eval_refinement R D (LIST_REL R)
    (evaluate s env (xs ++ ys)) (evaluate s' env' (xs' ++ ys')) := by
  rintro ⟨h,hk⟩
  haveI : Nonempty φ := ⟨s.ffi.ffi_state⟩
  rw [evalSemProps.evaluate_append,evalSemProps.evaluate_append]
  rcases h with h|h
  · generalize evaluate s env xs = a at *
    obtain ⟨t,r⟩ := a
    change r = _ at h
    subst r
    exact .inl rfl
  · obtain ⟨t,r,u,q,he,hf,hs,hh⟩ := Aux.M8PartA.outcome h
    have hc := evalSem.evaluate_clock.1 _ _ _ _ _ he
    rw [he,hf]
    rcases hh with ⟨vs,ws,rfl,rfl,hl⟩|⟨x,y,rfl,rfl,hr⟩|⟨a,rfl,rfl⟩
    · dsimp only
      rcases hk t u ⟨hc,hs⟩ with h|h
      · generalize evaluate t env ys = a at *
        obtain ⟨t',r⟩ := a
        change r = _ at h
        subst r
        exact .inl rfl
      · obtain ⟨t',r,u',q,he,hf,hs,hh⟩ := Aux.M8PartA.outcome h
        rw [he,hf]
        rcases hh with ⟨vs',ws',rfl,rfl,hl'⟩|⟨x,y,rfl,rfl,hr⟩|⟨a,rfl,rfl⟩
        · exact .inr ⟨hs,Aux.LIST_REL_append R _ _ _ _ hl hl'⟩
        · exact .inr ⟨hs,hr⟩
        · exact .inr ⟨hs,rfl⟩
    · exact .inr ⟨hs,hr⟩
    · exact .inr ⟨hs,rfl⟩

/- HOL4: LIST_REL (λe e'.
    ∀(t:'ffi evalSem$state) t'.
      t.clock ≤ clock ∧ lift_state_rel R D t t' ⇒
      lift_eval_refinement R D (LIST_REL R)
        (evaluate t env [e]) (evaluate t' env' [e'])) es es' ⇒
  ∀(s:'ffi evalSem$state) s'.
    s.clock ≤ clock ∧ lift_state_rel R D s s' ⇒
    lift_eval_refinement R D (LIST_REL R)
      (evaluate s env es) (evaluate s' env' es') -/
theorem lift_evaluate_list_refinement {φ : Type} (R : VR) (D : DR)
    (clock : Nat) (env env' : sem_env v) (es es' : List exp) :
  LIST_REL (fun e e' => ∀ (t t' : evalSem.state φ), t.clock ≤ clock ∧ lift_state_rel R D t t' →
    lift_eval_refinement R D (LIST_REL R) (evaluate t env [e]) (evaluate t' env' [e'])) es es' →
  ∀ (s s' : evalSem.state φ), s.clock ≤ clock ∧ lift_state_rel R D s s' →
    lift_eval_refinement R D (LIST_REL R) (evaluate s env es) (evaluate s' env' es') := by
  intro h
  induction es generalizing es' with
  | nil =>
    cases es' with
    | nil =>
      rintro s s' ⟨_,hs⟩
      rw [evaluate,evaluate]
      exact .inr ⟨hs,True.intro⟩
    | cons => cases h
  | cons e es ih =>
    cases es' with
    | nil => cases h
    | cons f fs =>
      rintro s s' ⟨hc,hs⟩
      exact lift_evaluate_append_refinement R D s s' env env' [e] [f] es fs
        ⟨h.1 _ _ ⟨hc,hs⟩,fun t t' hh => ih fs h.2 t t' ⟨Nat.le_trans hh.1 hc,hh.2⟩⟩

/- HOL4: lift_eval_refinement R D (LIST_REL R)
    (evaluate (s:'ffi evalSem$state) env [e]) (evaluate s' env' [e']) ⇒
  ∃t r t' r'.
    evaluate s env [e] = (t,r) ∧ evaluate s' env' [e'] = (t',r') ∧
    t.clock ≤ s.clock ∧
    (r = Rerr (Rabort Rtype_error) ∨
     lift_state_rel R D t t' ∧
     ((∃v v'. r = Rval [v] ∧ r' = Rval [v'] ∧ R v v') ∨
      (∃v v'. r = Rerr (Rraise v) ∧ r' = Rerr (Rraise v') ∧ R v v') ∨
      (∃a. r = Rerr (Rabort a) ∧ r' = Rerr (Rabort a)))) -/
theorem lift_eval_refinement_single : lift_eval_refinement R D (LIST_REL R)
    (evaluate (s: evalSem.state ffi) env [e]) (evaluate s' env' [e']) →
  ∃ t r t' r',
    evaluate s env [e] = (t,r) ∧ evaluate s' env' [e'] = (t',r') ∧
    t.clock ≤ s.clock ∧
    (r = Rerr (Rabort Rtype_error) ∨
     lift_state_rel R D t t' ∧
     ((∃ v v', r = Rval [v] ∧ r' = Rval [v'] ∧ R v v') ∨
      (∃ v v', r = Rerr (Rraise v) ∧ r' = Rerr (Rraise v') ∧ R v v') ∨
      (∃ a, r = Rerr (Rabort a) ∧ r' = Rerr (Rabort a)))) := by
  intro h
  letI : Nonempty ffi := ⟨s.ffi.ffi_state⟩
  generalize he : evaluate s env [e] = a at h
  generalize hf : evaluate s' env' [e'] = b at h
  obtain ⟨t,r⟩ := a
  obtain ⟨u,q⟩ := b
  refine ⟨_,_,_,_,rfl,rfl,evalSem.evaluate_clock.1 _ _ _ _ _ he,?_⟩
  rcases h with ht|⟨hs,hr⟩
  · exact .inl ht
  refine .inr ⟨hs,?_⟩
  change lift_result_rel _ _ r q at hr
  rcases lift_result_rel_cases.mp hr with ⟨xs,ys,rfl,rfl,hl⟩|hr
  · obtain ⟨x,rfl⟩ := evalSemProps.evaluate_sing _ _ _ _ _ he
    obtain ⟨y,rfl⟩ := evalSemProps.evaluate_sing _ _ _ _ _ hf
    exact .inl ⟨x,y,rfl,rfl,hl.1⟩
  · exact .inr hr

/- HOL4: ∀ds e. lift_declared_value ds e ⇒
    ∀ds'. set ds ⊆ set ds' ⇒ lift_declared_value ds' e -/
theorem lift_declared_value_mono : ∀ ds e, lift_declared_value ds e →
  ∀ ds', SUBSET (LIST_TO_SET ds) (LIST_TO_SET ds') → lift_declared_value ds' e := by
  intro ds e he ds' hs P hl hf hv hc
  exact he P hl hf (fun l x b hb => hv l x b (hs _ hb)) hc

/- HOL4: ∀ds base final. lift_global_decs ds base final ⇒
    ∀name.
      IS_SOME (nsLookup base.v (Short name)) ∨
      (∃loc body. MEM (Dlet loc (Pvar name) body) ds) ⇒
      IS_SOME (nsLookup final.v (Short name)) -/
theorem lift_global_decs_defined : ∀ ds base final, lift_global_decs ds base final →
    ∀ name,
      IS_SOME (nsLookup base.v (Short name)) ∨
      (∃ loc body, MEM (Dlet loc (Pvar name) body) ds) →
      IS_SOME (nsLookup final.v (Short name)) := by
  intro ds base final hg
  induction hg with
  | nil =>
    intro x h
    simpa using h
  | @valDecl s n e a ds t hv hc hs ih =>
    intro x hx
    apply ih
    by_cases h : x = n
    · left
      simp [namespaceProps.Aux.nsLookup_nsBind_eq,h,IS_SOME]
    rcases hx with hsome|⟨l,b,hm⟩
    · left
      simpa [namespaceProps.Aux.nsLookup_nsBind_eq,h] using hsome
    · right
      exact ⟨l,b,by simpa [h] using hm⟩
  | @recDecl s fs ds t hd hc hs ih =>
    intro x hx
    apply ih
    rcases hx with hsome|⟨l,b,hm⟩
    · left
      simp only [nsLookup_build_rec_env]
      split
      · trivial
      · exact hsome
    · right
      exact ⟨l,b,by simpa using hm⟩

/- HOL4: ∀ds e. lift_declared_value ds e ⇒
    ∀base final.
      lift_global_decs (REVERSE ds) base final ∧ check_exp_constructors final.c e ⇒
      value_ready final e -/
theorem lift_declared_value_ready : ∀ ds e, lift_declared_value ds e →
    ∀ base final,
      lift_global_decs (REVERSE ds) base final ∧ check_exp_constructors final.c e →
      value_ready final e := by
  intro ds e he base final h
  have hd := h.1
  have hc := h.2
  clear h
  revert hc
  apply he (fun e => check_exp_constructors final.c e → value_ready final e)
  · exact fun l _ _ hl _ _ _ _ _ => hl l
  · exact fun x b _ _ _ hf _ _ _ _ => hf x b
  · intro l x b hm _ P _ _ hi _ _ _
    have hs := lift_global_decs_defined _ _ _ hd x (.inr ⟨l,b,by simpa [REVERSE] using hm⟩)
    cases hv : nsLookup final.v (Short x) with
    | none => rw [hv] at hs; cases hs
    | some v => exact hi _ _ hv
  · intro c es hs h P hl hf hi hcon ht hn
    rw [check_exp_constructors] at h
    apply hcon
    refine ⟨h.1,?_⟩
    have ha := h.2
    clear h
    induction es with
    | nil => trivial
    | cons a es ih =>
      exact ⟨hs.1 ha.1 P hl hf hi hcon ht hn,ih hs.2 ha.2⟩

/- HOL4: env.c = env'.c ∧ LENGTH es = LENGTH es' ∧
  lift_state_rel (lift_value_rel C E) D (s:'ffi evalSem$state) s' ∧
  lift_eval_refinement (lift_value_rel C E) D (LIST_REL (lift_value_rel C E))
    (evaluate s env (REVERSE es)) (evaluate s' env' (REVERSE es')) ⇒
  lift_eval_refinement (lift_value_rel C E) D (LIST_REL (lift_value_rel C E))
    (evaluate s env [Con cn es]) (evaluate s' env' [Con cn es']) -/
theorem lift_evaluate_con_refinement {φ : Type} (C : VR) (E : EnvV → EnvV → Prop) (D : DR)
    (s s' : evalSem.state φ) (env env' : sem_env v) (es es' : List exp) (cn : Option («namespace».id modN conN)) : env.c = env'.c ∧ LENGTH es = LENGTH es' ∧
  lift_state_rel (lift_value_rel C E) D s s' ∧
  lift_eval_refinement (lift_value_rel C E) D (LIST_REL (lift_value_rel C E))
    (evaluate s env (REVERSE es)) (evaluate s' env' (REVERSE es')) →
  lift_eval_refinement (lift_value_rel C E) D (LIST_REL (lift_value_rel C E))
    (evaluate s env [Con cn es]) (evaluate s' env' [Con cn es']) := by
  rintro ⟨hc,hn,_,h⟩
  rw [evaluate,evaluate,← hc,← hn]
  split
  · rcases h with h|h
    · generalize evaluate s env (REVERSE es) = a at *
      obtain ⟨t,r⟩ := a
      change r = _ at h
      subst r
      exact .inl rfl
    · obtain ⟨t,r,u,q,he,hf,hs,hh⟩ := Aux.M8PartA.outcome h
      rw [he,hf]
      rcases hh with ⟨xs,ys,rfl,rfl,hl⟩|⟨x,y,rfl,rfl,hr⟩|⟨a,rfl,rfl⟩
      · have hb := lift_value_rel_build_conv C E _ _ env.c cn (Aux.M8PartA.rel_rev hl)
        dsimp only
        cases h1 : build_conv env.c cn (REVERSE xs) <;> cases h2 : build_conv env.c cn (REVERSE ys) <;>
          rw [h1,h2] at hb
        · exact .inl rfl
        · cases hb
        · cases hb
        · exact .inr ⟨hs,hb,trivial⟩
      · exact .inr ⟨hs,hr⟩
      · exact .inr ⟨hs,rfl⟩
  · exact .inl rfl

/- HOL4: lift_eval_refinement R D (LIST_REL R)
    (evaluate s env [e]) (evaluate s' env' [e']) ⇒
  lift_eval_refinement R D (LIST_REL R)
    (evaluate s env [Raise e]) (evaluate s' env' [Raise e']) -/
theorem lift_evaluate_raise_refinement : lift_eval_refinement R D (LIST_REL R)
    (evaluate s env [e]) (evaluate s' env' [e']) →
  lift_eval_refinement R D (LIST_REL R)
    (evaluate s env [Raise e]) (evaluate s' env' [Raise e']) := by
  intro h
  obtain ⟨t,r,u,q,he,hf,_,hh⟩ := lift_eval_refinement_single h
  rw [evaluate,evaluate,he,hf]
  rcases hh with rfl|⟨hs,⟨x,y,rfl,rfl,hr⟩|⟨x,y,rfl,rfl,hr⟩|⟨a,rfl,rfl⟩⟩
  · exact .inl rfl
  · exact .inr ⟨hs,hr⟩
  · exact .inr ⟨hs,hr⟩
  · exact .inr ⟨hs,rfl⟩

/- HOL4: lift_eval_refinement R D (LIST_REL R)
    (evaluate s env [e]) (evaluate s' env' [e']) ⇒
  lift_eval_refinement R D (LIST_REL R)
    (evaluate s env [Assert e sa]) (evaluate s' env' [e']) -/
theorem lift_evaluate_assert_refinement : lift_eval_refinement R D (LIST_REL R)
    (evaluate s env [e]) (evaluate s' env' [e']) →
  lift_eval_refinement R D (LIST_REL R)
    (evaluate s env [Assert e sa]) (evaluate s' env' [e']) := by
  intro h
  rw [evalSem.evaluate]
  generalize evalSem.evaluate s env [e] = z at *
  rcases z with ⟨t,vs|err⟩
  · simp only
    split
    · exact h
    · exact .inl rfl
  · exact h

/- HOL4: lift_eval_refinement R D (LIST_REL R)
    (evaluate (s:'ffi evalSem$state) source [rhs])
    (evaluate s' target [rhs']) ∧
  (∀(t:'ffi evalSem$state) t' value value'.
    t.clock ≤ s.clock ∧ lift_state_rel R D t t' ∧ R value value' ⇒
    lift_eval_refinement R D (LIST_REL R)
      (evaluate t {source with v := nsOptBind name value source.v} [body])
      (evaluate t' {target with v := nsOptBind name' value' target.v} [body'])) ⇒
  lift_eval_refinement R D (LIST_REL R)
    (evaluate s source [Let name rhs body])
    (evaluate s' target [Let name' rhs' body']) -/
theorem lift_evaluate_let_refinement {φ : Type} (R : VR) (D : DR)
    (s s' : evalSem.state φ) (source target : sem_env v) (name name' : Option varN) (rhs rhs' body body' : exp) : lift_eval_refinement R D (LIST_REL R)
    (evaluate s source [rhs]) (evaluate s' target [rhs']) ∧
  (∀ (t t' : evalSem.state φ) value value', t.clock ≤ s.clock ∧ lift_state_rel R D t t' ∧ R value value' →
    lift_eval_refinement R D (LIST_REL R)
      (evaluate t {source with v := nsOptBind name value source.v} [body])
      (evaluate t' {target with v := nsOptBind name' value' target.v} [body'])) →
  lift_eval_refinement R D (LIST_REL R)
    (evaluate s source [Let name rhs body]) (evaluate s' target [Let name' rhs' body']) := by
  rintro ⟨h,hk⟩
  letI : Nonempty φ := ⟨s.ffi.ffi_state⟩
  obtain ⟨t,r,u,q,he,hf,hc,hh⟩ := lift_eval_refinement_single h
  rw [evaluate,evaluate,(evalSem.fix_clock_evaluate s _ _ []).1,
    (evalSem.fix_clock_evaluate s' _ _ []).1,he,hf]
  rcases hh with rfl|⟨hs,⟨x,y,rfl,rfl,hr⟩|⟨x,y,rfl,rfl,hr⟩|⟨a,rfl,rfl⟩⟩
  · exact .inl rfl
  · exact hk _ _ _ _ ⟨hc,hs,hr⟩
  · exact .inr ⟨hs,hr⟩
  · exact .inr ⟨hs,rfl⟩

/- HOL4: env.c = env'.c ∧ MAP FST pes = MAP FST pes' ∧
  lift_eval_refinement (lift_value_rel C E) D (LIST_REL (lift_value_rel C E))
    (evaluate (s:'ffi evalSem$state) env [e])
    (evaluate s' env' [e']) ∧
  (∀(t:'ffi evalSem$state) t' v v'.
    t.clock ≤ s.clock ∧ lift_state_rel (lift_value_rel C E) D t t' ∧
    lift_value_rel C E v v' ⇒
    lift_eval_refinement (lift_value_rel C E) D (LIST_REL (lift_value_rel C E))
      (evaluate_match t env v pes v) (evaluate_match t' env' v' pes' v')) ⇒
  lift_eval_refinement (lift_value_rel C E) D (LIST_REL (lift_value_rel C E))
    (evaluate s env [Handle e pes]) (evaluate s' env' [Handle e' pes']) -/
theorem lift_evaluate_handle_refinement {φ : Type} (C : VR) (E : EnvV → EnvV → Prop) (D : DR)
    (s s' : evalSem.state φ) (env env' : sem_env v) (e e' : exp) (pes pes' : Rows) : env.c = env'.c ∧ MAP Prod.fst pes = MAP Prod.fst pes' ∧
  lift_eval_refinement (lift_value_rel C E) D (LIST_REL (lift_value_rel C E))
    (evaluate s env [e]) (evaluate s' env' [e']) ∧
  (∀ (t t' : evalSem.state φ) v v', t.clock ≤ s.clock ∧ lift_state_rel (lift_value_rel C E) D t t' ∧
    lift_value_rel C E v v' →
    lift_eval_refinement (lift_value_rel C E) D (LIST_REL (lift_value_rel C E))
      (evaluate_match t env v pes v) (evaluate_match t' env' v' pes' v')) →
  lift_eval_refinement (lift_value_rel C E) D (LIST_REL (lift_value_rel C E))
    (evaluate s env [Handle e pes]) (evaluate s' env' [Handle e' pes']) := by
  rintro ⟨hec,hp,h,hk⟩
  letI : Nonempty φ := ⟨s.ffi.ffi_state⟩
  obtain ⟨t,r,u,q,he,hf,hc,hh⟩ := lift_eval_refinement_single h
  rw [evaluate,evaluate,(evalSem.fix_clock_evaluate s _ _ []).1,
    (evalSem.fix_clock_evaluate s' _ _ []).1,he,hf]
  rcases hh with rfl|⟨hs,⟨x,y,rfl,rfl,hr⟩|⟨x,y,rfl,rfl,hr⟩|⟨a,rfl,rfl⟩⟩
  · exact .inl rfl
  · exact .inr ⟨hs,hr,trivial⟩
  · have hm := lift_can_pmatch_all (MAP Prod.fst pes) env.c _ _ x y C E ⟨hr,hs.2.2.2.2.2.2⟩
    dsimp only 
    rw [← hec,← hp,hm]
    split
    · exact hk _ _ _ _ ⟨hc,hs,hr⟩
    · exact .inl rfl
  · exact .inr ⟨hs,rfl⟩

/- HOL4: ∀pes pes' (s:'ffi evalSem$state) s' v v' err err'.
    LIST_REL (λ(p,e) (p',e'). p = p' ∧
      ∀(t:'ffi evalSem$state) t' bindings bindings'.
        t.clock ≤ s.clock ∧ MAP FST bindings = pat_bindings p ∧
        lift_state_rel (lift_value_rel C E) D t t' ∧
        LIST_REL (λa b. a.1 = b.1 ∧ lift_value_rel C E a.2 b.2)
          bindings bindings' ⇒
        lift_eval_refinement (lift_value_rel C E) D (LIST_REL (lift_value_rel C E))
          (evaluate t {env with v := nsAppend (alist_to_ns bindings) env.v} [e])
          (evaluate t' {env' with v := nsAppend (alist_to_ns bindings') env'.v} [e']))
      pes pes' ∧
    env.c = env'.c ∧ lift_state_rel (lift_value_rel C E) D s s' ∧
    lift_value_rel C E v v' ∧ lift_value_rel C E err err' ⇒
    lift_eval_refinement (lift_value_rel C E) D (LIST_REL (lift_value_rel C E))
      (evaluate_match s env v pes err) (evaluate_match s' env' v' pes' err') -/
theorem lift_evaluate_match_list_refinement {φ : Type} (C : VR) (E : EnvV → EnvV → Prop) (D : DR)
    (s s' : evalSem.state φ) (env env' : sem_env v) (pes pes' : Rows) (v v' err err' : semanticPrimitives.v) :
  LIST_REL (fun (p,e) (p',e') => p = p' ∧
    ∀ (t t' : evalSem.state φ) bindings bindings', t.clock ≤ s.clock ∧ MAP Prod.fst bindings = pat_bindings p ∧
      lift_state_rel (lift_value_rel C E) D t t' ∧
      LIST_REL (fun a b => a.1 = b.1 ∧ lift_value_rel C E a.2 b.2) bindings bindings' →
      lift_eval_refinement (lift_value_rel C E) D (LIST_REL (lift_value_rel C E))
        (evaluate t {env with v := nsAppend (alist_to_ns bindings) env.v} [e])
        (evaluate t' {env' with v := nsAppend (alist_to_ns bindings') env'.v} [e'])) pes pes' ∧
  env.c = env'.c ∧ lift_state_rel (lift_value_rel C E) D s s' ∧
  lift_value_rel C E v v' ∧ lift_value_rel C E err err' →
  lift_eval_refinement (lift_value_rel C E) D (LIST_REL (lift_value_rel C E))
    (evaluate_match s env v pes err) (evaluate_match s' env' v' pes' err') := by
  rintro ⟨h,hc,hs,hv,he⟩
  induction pes generalizing pes' with
  | nil =>
    cases pes' with
    | nil => rw [evaluate_match,evaluate_match]; exact .inr ⟨hs,he⟩
    | cons => cases h
  | cons a ps ih =>
    cases pes' with
    | nil => cases h
    | cons b qs =>
      obtain ⟨p,e⟩ := a
      obtain ⟨q,f⟩ := b
      simp only [LIST_REL] at h
      obtain ⟨⟨rfl,hk⟩,ht⟩ := h
      rw [evaluate_match,evaluate_match,← hc]
      split
      · rename_i hd
        have hm := lift_value_rel_pmatch.1 env.c s.refs s'.refs p v v' [] [] C E
          ⟨hv,True.intro,fun n => LIST_REL_OPTREL_store_lookup _ _ _ n hs.2.2.2.2.2.2⟩
        generalize ha : pmatch env.c s.refs p v [] = a at *
        generalize hb : pmatch env.c s'.refs p v' [] = b at *
        cases a <;> cases b <;> simp only [lift_match_rel] at hm ⊢ <;> try contradiction
        all_goals
          first
          | exact ih _ ht
          | exact .inr ⟨hs,rfl⟩
          | obtain ⟨bindings,rfl,hmap⟩ := Aux.pmatch_ext _ _ _ _ _ _ ha
            obtain ⟨bindings',rfl,hmap'⟩ := Aux.pmatch_ext _ _ _ _ _ _ hb
            simp only [List.append_nil] at hm
            have hbody := hk _ _ bindings bindings' ⟨Nat.le_refl _,hmap,hs,hm⟩
            simpa only [List.append_nil, hc] using hbody
      · exact .inl rfl

/- HOL4: env.c = env'.c ∧ MAP FST pes = MAP FST pes' ∧
  lift_eval_refinement (lift_value_rel C E) D (LIST_REL (lift_value_rel C E))
    (evaluate (s:'ffi evalSem$state) env [e])
    (evaluate s' env' [e']) ∧
  (∀(t:'ffi evalSem$state) t' v v'.
    t.clock ≤ s.clock ∧ lift_state_rel (lift_value_rel C E) D t t' ∧
    lift_value_rel C E v v' ⇒
    lift_eval_refinement (lift_value_rel C E) D (LIST_REL (lift_value_rel C E))
      (evaluate_match t env v pes bind_exn_v)
      (evaluate_match t' env' v' pes' bind_exn_v)) ⇒
  lift_eval_refinement (lift_value_rel C E) D (LIST_REL (lift_value_rel C E))
    (evaluate s env [Mat e pes]) (evaluate s' env' [Mat e' pes']) -/
theorem lift_evaluate_mat_refinement {φ : Type} (C : VR) (E : EnvV → EnvV → Prop) (D : DR)
    (s s' : evalSem.state φ) (env env' : sem_env v) (e e' : exp) (pes pes' : Rows) : env.c = env'.c ∧ MAP Prod.fst pes = MAP Prod.fst pes' ∧
  lift_eval_refinement (lift_value_rel C E) D (LIST_REL (lift_value_rel C E))
    (evaluate s env [e]) (evaluate s' env' [e']) ∧
  (∀ (t t' : evalSem.state φ) v v', t.clock ≤ s.clock ∧ lift_state_rel (lift_value_rel C E) D t t' ∧
    lift_value_rel C E v v' →
    lift_eval_refinement (lift_value_rel C E) D (LIST_REL (lift_value_rel C E))
      (evaluate_match t env v pes bind_exn_v) (evaluate_match t' env' v' pes' bind_exn_v)) →
  lift_eval_refinement (lift_value_rel C E) D (LIST_REL (lift_value_rel C E))
    (evaluate s env [Mat e pes]) (evaluate s' env' [Mat e' pes']) := by
  rintro ⟨hec,hp,h,hk⟩
  letI : Nonempty φ := ⟨s.ffi.ffi_state⟩
  obtain ⟨t,r,u,q,he,hf,hc,hh⟩ := lift_eval_refinement_single h
  rw [evaluate,evaluate,(evalSem.fix_clock_evaluate s _ _ []).1,
    (evalSem.fix_clock_evaluate s' _ _ []).1,he,hf]
  rcases hh with rfl|⟨hs,⟨x,y,rfl,rfl,hr⟩|⟨x,y,rfl,rfl,hr⟩|⟨a,rfl,rfl⟩⟩
  · exact .inl rfl
  · have hm := lift_can_pmatch_all (MAP Prod.fst pes) env.c _ _ x y C E ⟨hr,hs.2.2.2.2.2.2⟩
    dsimp only [HD]
    rw [← hec,← hp,hm]
    split
    · exact hk _ _ _ _ ⟨hc,hs,hr⟩
    · exact .inl rfl
  · exact .inr ⟨hs,hr⟩
  · exact .inr ⟨hs,rfl⟩

/- HOL4: lift_eval_refinement (lift_value_rel C E) D (LIST_REL (lift_value_rel C E))
    (evaluate (s:'ffi evalSem$state) env [e1]) (evaluate s' env' [e1']) ∧
  (∀(t:'ffi evalSem$state) t'.
    t.clock ≤ s.clock ∧ lift_state_rel (lift_value_rel C E) D t t' ⇒
    lift_eval_refinement (lift_value_rel C E) D (LIST_REL (lift_value_rel C E))
      (evaluate t env [e2]) (evaluate t' env' [e2'])) ∧
  (∀(t:'ffi evalSem$state) t'.
    t.clock ≤ s.clock ∧ lift_state_rel (lift_value_rel C E) D t t' ⇒
    lift_eval_refinement (lift_value_rel C E) D (LIST_REL (lift_value_rel C E))
      (evaluate t env [e3]) (evaluate t' env' [e3'])) ⇒
  lift_eval_refinement (lift_value_rel C E) D (LIST_REL (lift_value_rel C E))
    (evaluate s env [If e1 e2 e3]) (evaluate s' env' [If e1' e2' e3']) -/
theorem lift_evaluate_if_refinement {φ : Type} (C : VR) (E : EnvV → EnvV → Prop) (D : DR)
    (s s' : evalSem.state φ) (env env' : sem_env v) (e1 e1' e2 e2' e3 e3' : exp) : lift_eval_refinement (lift_value_rel C E) D (LIST_REL (lift_value_rel C E))
    (evaluate s env [e1]) (evaluate s' env' [e1']) ∧
  (∀ (t t' : evalSem.state φ), t.clock ≤ s.clock ∧ lift_state_rel (lift_value_rel C E) D t t' →
    lift_eval_refinement (lift_value_rel C E) D (LIST_REL (lift_value_rel C E))
      (evaluate t env [e2]) (evaluate t' env' [e2'])) ∧
  (∀ (t t' : evalSem.state φ), t.clock ≤ s.clock ∧ lift_state_rel (lift_value_rel C E) D t t' →
    lift_eval_refinement (lift_value_rel C E) D (LIST_REL (lift_value_rel C E))
      (evaluate t env [e3]) (evaluate t' env' [e3'])) →
  lift_eval_refinement (lift_value_rel C E) D (LIST_REL (lift_value_rel C E))
    (evaluate s env [If e1 e2 e3]) (evaluate s' env' [If e1' e2' e3']) := by
  rintro ⟨h,hk,hj⟩
  letI : Nonempty φ := ⟨s.ffi.ffi_state⟩
  obtain ⟨t,r,u,q,he,hf,hc,hh⟩ := lift_eval_refinement_single h
  obtain ⟨_,_,_,_,_,_,_,_,_,hlog,hif,_⟩ := evalSem.evaluate_def (φ := φ)
  rw [hif,hif,he,hf]
  rcases hh with rfl|⟨hs,⟨x,y,rfl,rfl,hr⟩|⟨x,y,rfl,rfl,hr⟩|⟨a,rfl,rfl⟩⟩
  · exact .inl rfl
  · have hb : ∀ b, x = Boolv b → y = Boolv b := by
      intro b hx
      subst x
      exact (Aux.form_Boolv_left (Aux.form_shape (lift_value_rel_shape C E)) hr)
    simp only [HD,do_if]
    by_cases hx : x = Boolv True
    · simp only [if_pos hx,if_pos (hb _ hx)]
      exact hk _ _ ⟨hc,hs⟩
    · by_cases hz : x = Boolv False
      · have hy : y ≠ Boolv True := by rw [hb _ hz]; simp [Boolv]
        simp only [if_neg hx,if_neg hy,if_pos hz,if_pos (hb _ hz)]
        exact hj _ _ ⟨hc,hs⟩
      · simp only [if_neg hx,if_neg hz]
        exact .inl rfl
  · exact .inr ⟨hs,hr⟩
  · exact .inr ⟨hs,rfl⟩

/- HOL4: lift_eval_refinement (lift_value_rel C E) D (LIST_REL (lift_value_rel C E))
    (evaluate (s:'ffi evalSem$state) env [e1])
    (evaluate s' env' [e1']) ∧
  (∀(t:'ffi evalSem$state) t'.
    t.clock ≤ s.clock ∧ lift_state_rel (lift_value_rel C E) D t t' ⇒
    lift_eval_refinement (lift_value_rel C E) D (LIST_REL (lift_value_rel C E))
      (evaluate t env [e2]) (evaluate t' env' [e2'])) ⇒
  lift_eval_refinement (lift_value_rel C E) D (LIST_REL (lift_value_rel C E))
    (evaluate s env [Log lop e1 e2]) (evaluate s' env' [Log lop e1' e2']) -/
theorem lift_evaluate_log_refinement {φ : Type} (C : VR) (E : EnvV → EnvV → Prop) (D : DR)
    (s s' : evalSem.state φ) (env env' : sem_env v) (lop : ast.lop) (e1 e1' e2 e2' : exp) : lift_eval_refinement (lift_value_rel C E) D (LIST_REL (lift_value_rel C E))
    (evaluate s env [e1]) (evaluate s' env' [e1']) ∧
  (∀ (t t' : evalSem.state φ), t.clock ≤ s.clock ∧ lift_state_rel (lift_value_rel C E) D t t' →
    lift_eval_refinement (lift_value_rel C E) D (LIST_REL (lift_value_rel C E))
      (evaluate t env [e2]) (evaluate t' env' [e2'])) →
  lift_eval_refinement (lift_value_rel C E) D (LIST_REL (lift_value_rel C E))
    (evaluate s env [Log lop e1 e2]) (evaluate s' env' [Log lop e1' e2']) := by
  rintro ⟨h,hk⟩
  letI : Nonempty φ := ⟨s.ffi.ffi_state⟩
  obtain ⟨t,r,u,q,he,hf,hc,hh⟩ := lift_eval_refinement_single h
  obtain ⟨_,_,_,_,_,_,_,_,_,hlog,hif,_⟩ := evalSem.evaluate_def (φ := φ)
  rw [hlog,hlog,he,hf]
  rcases hh with rfl|⟨hs,⟨x,y,rfl,rfl,hr⟩|⟨x,y,rfl,rfl,hr⟩|⟨a,rfl,rfl⟩⟩
  · exact .inl rfl
  · have hb : ∀ b, x = Boolv b → y = Boolv b := by
      intro b hx
      subst x
      exact (Aux.form_Boolv_left (Aux.form_shape (lift_value_rel_shape C E)) hr)
    have step : x = y ∨ (x ≠ Boolv True ∧ x ≠ Boolv False) := by
      by_cases ha : x = Boolv True
      · exact .inl (ha.trans (hb _ ha).symm)
      by_cases ha' : x = Boolv False
      · exact .inl (ha'.trans (hb _ ha').symm)
      exact .inr ⟨ha,ha'⟩
    rcases step with rfl|⟨ha,hb'⟩
    · simp only [HD,do_log]
      by_cases h1 : lop = Andalso ∧ x = Boolv True ∨ lop = Orelse ∧ x = Boolv False
      · simp only [if_pos h1]; exact hk _ _ ⟨hc,hs⟩
      · simp only [if_neg h1]
        by_cases h2 : lop = Andalso ∧ x = Boolv False ∨ lop = Orelse ∧ x = Boolv True <;> simp only [h2,if_true,if_false]
        · exact .inr ⟨hs,hr,trivial⟩
        · exact .inl rfl
    · simp [HD,do_log,ha,hb',lift_eval_refinement]
  · exact .inr ⟨hs,hr⟩
  · exact .inr ⟨hs,rfl⟩

/- HOL4: annotate_exp t (Var id) = (tree,limit,captures) ⇒
  lower_exp mode bound ren st tree = (Var (rename_var ren id),st) ∧
  lift_exp mode bound ren st tree = (Var (rename_var ren id),st) -/
theorem lift_annotated_variable (id : IdN) : annotate_exp t (Ident id) = (tree,limit,captures) →
  lower_exp mode bound ren st tree = (Ident (rename_var ren id),st) ∧
  lift_exp mode bound ren st tree = (Ident (rename_var ren id),st) := by
  intro h
  cases id <;> simp only [annotate_exp,Prod.mk.injEq] at h <;>
    rw [← h.1] <;> simp [lift_exp,lower_exp]

/- HOL4: annotate_exp t (Lit lit) = (tree,limit,captures) ∧
  (lower_exp mode bound ren st tree = (compiled,st') ∨
   lift_exp mode bound ren st tree = (compiled,st')) ⇒
  (compiled = Lit lit ∧ st' = st) ∨ emit_value (Lit lit) st = (compiled,st') -/
theorem lift_annotated_literal (lit : ast.lit) : annotate_exp t (Lit lit) = (tree,limit,captures) ∧
  (lower_exp mode bound ren st tree = (compiled,st') ∨ lift_exp mode bound ren st tree = (compiled,st')) →
  (compiled = Lit lit ∧ st' = st) ∨ emit_value (Lit lit) st = (compiled,st') := by
  rintro ⟨h,hr⟩
  simp only [annotate_exp,Prod.mk.injEq] at h
  rw [← h.1] at hr
  rcases hr with hr|hr
  · simp [lower_exp] at hr
    exact .inl ⟨hr.1.symm,hr.2.symm⟩
  · rw [lift_exp] at hr
    split at hr
    · exact .inr (by simpa [lower_exp] using hr)
    · simp [lower_exp] at hr
      exact .inl ⟨hr.1.symm,hr.2.symm⟩

/- HOL4: annotate_exp t (Con cn es) = (tree,limit,captures) ∧
  annotate_exps t es = (trees,list_limit,list_captures) ∧
  (lower_exp mode bound ren st tree = (compiled,st') ∨
   lift_exp mode bound ren st tree = (compiled,st')) ⇒
  ∃child_mode arguments middle.
    lift_exps child_mode bound ren st trees = (arguments,middle) ∧
    ((child_mode = mode ∧ compiled = Con cn arguments ∧ st' = middle) ∨
     child_mode = LiftFunctions ∧ EVERY tree_value trees ∧
     maps_disjoint captures bound ∧
     emit_value (Con cn arguments) middle = (compiled,st')) -/
theorem lift_annotated_constructor : annotate_exp t (Con cn es) = (tree,limit,captures) ∧
  annotate_exps t es = (trees,list_limit,list_captures) ∧
  (lower_exp mode bound ren st tree = (compiled,st') ∨ lift_exp mode bound ren st tree = (compiled,st')) →
  ∃ child_mode arguments middle, lift_exps child_mode bound ren st trees = (arguments,middle) ∧
    ((child_mode = mode ∧ compiled = Con cn arguments ∧ st' = middle) ∨
      (child_mode = LiftFunctions ∧ EVERY tree_value trees ∧ maps_disjoint captures bound ∧
        emit_value (Con cn arguments) middle = (compiled,st'))) := by
  rintro ⟨ha,hb,h⟩
  rw [annotate_exp,hb] at ha
  cases ha
  have normal : lower_exp mode bound ren st (Lift (Con cn es) captures (EVERY tree_value trees) trees) =
      (compiled,st') → ∃ args mid, lift_exps mode bound ren st trees = (args,mid) ∧
        compiled = Con cn args ∧ st' = mid := by
    rw [lower_exp]
    generalize lift_exps mode bound ren st trees = z
    rcases z with ⟨args,mid⟩
    intro he
    cases he
    exact ⟨_,_,rfl,rfl,rfl⟩
  rcases h with h|h
  · obtain ⟨args,mid,he,hr⟩ := normal h
    exact ⟨mode,args,mid,he,.inl ⟨rfl,hr⟩⟩
  · rw [lift_exp] at h
    split at h
    · rename_i ht
      rw [lower_exp] at h
      generalize he : lift_exps LiftFunctions bound ren st trees = z at h
      rcases z with ⟨args,mid⟩
      exact ⟨_,_,_,he,.inr ⟨rfl,ht.1,ht.2.2.1,h⟩⟩
    · obtain ⟨args,mid,he,hr⟩ := normal h
      exact ⟨mode,args,mid,he,.inl ⟨rfl,hr⟩⟩

/- HOL4: lift_function_body bound ren st arg tree = (compiled,st') ⇒
  lower_exp LiftValues (bound |+ (arg,())) (fdomsub ren arg) st tree = (compiled,st') ∨
  lift_exp LiftValues (bound |+ (arg,())) (fdomsub ren arg) st tree = (compiled,st') -/
theorem lift_function_body_routes : lift_function_body bound ren st arg tree = (compiled,st') →
  lower_exp LiftValues (FUPDATE bound (arg,())) (fdomsub ren arg) st tree = (compiled,st') ∨
  lift_exp LiftValues (FUPDATE bound (arg,())) (fdomsub ren arg) st tree = (compiled,st') := by
  unfold lift_function_body
  split
  · exact Or.inl
  · exact Or.inr

/- HOL4: annotate_exp t (Fun arg body) = (tree,limit,captures) ∧
  annotate_exp t body = (body_tree,body_limit,body_captures) ∧
  (lower_exp mode bound ren st tree = (compiled,st') ∨
   lift_exp mode bound ren st tree = (compiled,st')) ⇒
  ∃body' body_state.
    lift_function_body bound ren st arg body_tree = (body',body_state) ∧
    ((compiled = Fun arg body' ∧ st' = body_state) ∨
     maps_disjoint captures bound ∧
     emit_value (Fun arg body') body_state = (compiled,st')) -/
theorem lift_annotated_function : annotate_exp t (Fun arg body) = (tree,limit,captures) ∧
  annotate_exp t body = (body_tree,body_limit,body_captures) ∧
  (lower_exp mode bound ren st tree = (compiled,st') ∨ lift_exp mode bound ren st tree = (compiled,st')) →
  ∃ body' body_state, lift_function_body bound ren st arg body_tree = (body',body_state) ∧
    ((compiled = Fun arg body' ∧ st' = body_state) ∨
      (maps_disjoint captures bound ∧ emit_value (Fun arg body') body_state = (compiled,st'))) := by
  rintro ⟨ha,hb,h⟩
  rw [annotate_exp,hb] at ha
  cases ha
  obtain ⟨d,s,hd⟩ : ∃ d s, lift_function_body bound ren st arg body_tree = (d,s) := ⟨_,_,rfl⟩
  refine ⟨d,s,hd,?_⟩
  rcases h with h|h
  · rw [lower_function_body,hd] at h
    cases h
    exact .inl ⟨rfl,rfl⟩
  · rw [lift_exp] at h
    split at h
    · rename_i he
      rw [lower_function_body,hd] at h
      exact .inr ⟨he.2.2.1,h⟩
    · rw [lower_function_body,hd] at h
      cases h
      exact .inl ⟨rfl,rfl⟩

/- HOL4: annotate_exp t e = (tree,limit,captures) ∧ source_dce$no_Open e ∧
  limit ≤ n ∧ lift_state_fresh (n,ds,used) ∧
  (lower_exp mode bound ren (n,ds,used) tree = (compiled,n1,ds1,used1) ∨
   lift_exp mode bound ren (n,ds,used) tree = (compiled,n1,ds1,used1)) ⇒
  lift_state_fresh (n1,ds1,used1) ∧
  lift_state_extends (n,ds,used) (n1,ds1,used1) ∧
  lift_state_decs_avoid (n,ds,used) (n1,ds1,used1) ∧
  exp_free_names compiled ⊆ lift_renamed_names ren (FDOM captures) ∪ FDOM used1 -/
theorem lift_annotated_state_properties : annotate_exp t e = (tree,limit,captures) ∧ source_dce.no_Open e ∧
  limit ≤ n ∧ lift_state_fresh (n,ds,used) ∧
  (lower_exp mode bound ren (n,ds,used) tree = (compiled,n1,ds1,used1) ∨
   lift_exp mode bound ren (n,ds,used) tree = (compiled,n1,ds1,used1)) →
  lift_state_fresh (n1,ds1,used1) ∧ lift_state_extends (n,ds,used) (n1,ds1,used1) ∧
  lift_state_decs_avoid (n,ds,used) (n1,ds1,used1) ∧
  SUBSET (exp_free_names compiled) (UNION (lift_renamed_names ren (FDOM captures)) (FDOM used1)) := by
  rintro ⟨ha,ho,hl,hf,h⟩
  have ht := annotate_tree_names_bounded.1 _ _ _ _ _ ⟨ha,ho⟩
  have hs := lift_annotated_free_names.1 _ _ _ _ _ ⟨ha,ho⟩ _ _ _ _ _ _ h
  rw [annotate_free_names.1 _ _ _ _ _ ⟨ha,ho⟩]
  rcases h with h|h
  · obtain ⟨hu,hd⟩ := (lift_exp_fresh (limit := limit)).2.1 _ _ _ _ _ _ _ ⟨h,ht,hl,hf⟩
    exact ⟨hu,lift_exp_state_extends.2.1 _ _ _ _ _ _ _ h,hd,hs⟩
  · obtain ⟨hu,hd⟩ := (lift_exp_fresh (limit := limit)).1 _ _ _ _ _ _ _ ⟨h,ht,hl,hf⟩
    exact ⟨hu,lift_exp_state_extends.1 _ _ _ _ _ _ _ h,hd,hs⟩

/- HOL4: annotate_exp t e = (tree,limit,captures) ∧ source_dce$no_Open e ∧
    limit ≤ n ∧ lift_state_fresh (n,ds,used) ∧
    lift_exp mode bound ren (n,ds,used) tree = (compiled,n1,ds1,used1) ⇒
    lift_state_fresh (n1,ds1,used1) ∧ lift_state_extends (n,ds,used) (n1,ds1,used1) ∧
    lift_state_decs_avoid (n,ds,used) (n1,ds1,used1) ∧
    exp_free_names compiled ⊆ lift_renamed_names ren (FDOM captures) ∪ FDOM used1 -/
theorem lift_annotated_state_properties_lift :
  annotate_exp t e = (tree,limit,captures) ∧ source_dce.no_Open e ∧ limit ≤ n ∧
  lift_state_fresh (n,ds,used) ∧
  lift_exp mode bound ren (n,ds,used) tree = (compiled,n1,ds1,used1) →
  lift_state_fresh (n1,ds1,used1) ∧ lift_state_extends (n,ds,used) (n1,ds1,used1) ∧
  lift_state_decs_avoid (n,ds,used) (n1,ds1,used1) ∧
  SUBSET (exp_free_names compiled)
    (UNION (lift_renamed_names ren (FDOM captures)) (FDOM used1)) := by
  rintro ⟨ha,ho,hl,hf,h⟩
  exact lift_annotated_state_properties (mode := mode) (bound := bound) ⟨ha,ho,hl,hf,Or.inr h⟩

/- HOL4: ∀es.
    (∀e. MEM e es ⇒
      ∀t tree limit captures mode bound ren st compiled n1 ds1 used1.
        annotate_exp t e = (tree,limit,captures) ∧
        lift_exp mode bound ren st tree = (compiled,n1,ds1,used1) ⇒
        lift_declared_value ds1 compiled) ⇒
    ∀t trees limit captures mode bound ren st compiled n1 ds1 used1.
      annotate_exps t es = (trees,limit,captures) ∧
      lift_exps mode bound ren st trees = (compiled,n1,ds1,used1) ⇒
      EVERY (lift_declared_value ds1) compiled -/
theorem lift_exps_declared_values :
  (∀ e, e ∈ es → ∀ t tree limit captures mode bound ren st compiled n1 ds1 used1,
    annotate_exp t e = (tree,limit,captures) ∧ lift_exp mode bound ren st tree = (compiled,n1,ds1,used1) →
    lift_declared_value ds1 compiled) →
  ∀ t trees limit captures mode bound ren st compiled n1 ds1 used1,
    annotate_exps t es = (trees,limit,captures) ∧ lift_exps mode bound ren st trees = (compiled,n1,ds1,used1) →
    EVERY (lift_declared_value ds1) compiled := by
  intro h
  induction es with
  | nil =>
    rintro t ts l f m b r s ys n ds u ⟨ha,hl⟩
    cases ha
    rw [lift_exps] at hl
    cases hl
    trivial
  | cons e es ih =>
    rintro t ts l f m b r s ys n ds u ⟨ha,hl⟩
    obtain ⟨a,k,g,he⟩ : ∃ a k g, annotate_exp t e = (a,k,g) := ⟨_,_,_,rfl⟩
    obtain ⟨cs,j,w,hc⟩ : ∃ cs j w, annotate_exps t es = (cs,j,w) := ⟨_,_,_,rfl⟩
    have eq : ts = a::cs := by
      by_cases hn : es = []
      · subst es; cases hc
        simp only [annotate_exps,he,if_true,Prod.mk.injEq] at ha
        exact ha.1.symm
      · simp only [annotate_exps,he,if_neg hn,hc,Prod.mk.injEq] at ha
        exact ha.1.symm
    subst ts
    obtain ⟨d,k',ds',u',hd⟩ : ∃ d k' ds' u', lift_exp m b r s a = (d,k',ds',u') := ⟨_,_,_,_,rfl⟩
    obtain ⟨zs,v,hz⟩ : ∃ zs v, lift_exps m b r (k',ds',u') cs = (zs,v) := ⟨_,_,rfl⟩
    simp only [lift_exps,hd,hz,Prod.mk.injEq] at hl
    rcases hl with ⟨rfl,rfl⟩
    refine ⟨?_,ih (fun x hx => h _ (List.mem_cons_of_mem _ hx)) _ _ _ _ _ _ _ _ _ _ _ _ ⟨hc,hz⟩⟩
    have hv := h e List.mem_cons_self _ _ _ _ _ _ _ _ _ _ _ _ ⟨he,hd⟩
    obtain ⟨_,_,extra,hx⟩ := lift_exp_state_extends.2.2.1 _ _ _ _ _ _ _ hz
    change ds = extra ++ ds' at hx
    subst ds
    intro P lit fn ident con
    exact hv P lit fn (fun l x b hm => ident _ _ _ (List.mem_append.mpr (.inr hm))) con

/- HOL4: ∀e. constant_exp e ⇒
    ∀t tree limit captures mode bound ren st compiled n1 ds1 used1.
      annotate_exp t e = (tree,limit,captures) ∧
      (lower_exp mode bound ren st tree = (compiled,n1,ds1,used1) ∨
       lift_exp mode bound ren st tree = (compiled,n1,ds1,used1)) ⇒
      lift_declared_value ds1 compiled -/
theorem lift_constant_declared_value : ∀ e, constant_exp e →
  ∀ t tree limit captures mode bound ren st compiled n1 ds1 used1,
    annotate_exp t e = (tree,limit,captures) ∧
    (lower_exp mode bound ren st tree = (compiled,n1,ds1,used1) ∨
     lift_exp mode bound ren st tree = (compiled,n1,ds1,used1)) →
    lift_declared_value ds1 compiled := by
  intro e h
  have emit : ∀ d st a n ds u, emit_value d st = (a,n,ds,u) → lift_declared_value ds a := by
    rintro d ⟨k,xs,w⟩ a n ds u he
    cases he
    exact fun P _ _ hi _ => hi _ _ _ List.mem_cons_self
  let Q := fun e => ∀ t tree l f m b r s d n ds u, annotate_exp t e = (tree,l,f) ∧
    (lower_exp m b r s tree = (d,n,ds,u) ∨ lift_exp m b r s tree = (d,n,ds,u)) →
      lift_declared_value ds d
  apply h Q
  · rintro lit t tree l f m b r s d n ds u hh
    rcases lift_annotated_literal lit hh with ⟨rfl,_⟩|he
    · exact fun _ hl _ _ _ => hl _
    · exact emit _ _ _ _ _ _ he
  · rintro x e t tree l f m b r s d n ds u ⟨ha,hh⟩
    obtain ⟨a,k,g,he⟩ : ∃ a k g, annotate_exp t e = (a,k,g) := ⟨_,_,_,rfl⟩
    obtain ⟨d',s',_,⟨rfl,_⟩|⟨_,hv⟩⟩ := lift_annotated_function ⟨ha,he,hh⟩
    · exact fun _ _ hf _ _ => hf _ _
    · exact emit _ _ _ _ _ _ hv
  · rintro c es ih t tree l f m b r s d n ds u ⟨ha,hh⟩
    obtain ⟨cs,k,g,he⟩ : ∃ cs k g, annotate_exps t es = (cs,k,g) := ⟨_,_,_,rfl⟩
    obtain ⟨m',args,s',hx,⟨_,rfl,rfl⟩|⟨_,_,_,hv⟩⟩ := lift_annotated_constructor ⟨ha,he,hh⟩
    · have all : ∀ xs, EVERY Q xs → ∀ x, x ∈ xs → Q x := by
        intro xs
        induction xs with
        | nil => simp
        | cons a xs hi =>
          intro hs x hx
          rcases List.mem_cons.mp hx with rfl|hx
          · exact hs.1
          · exact hi hs.2 _ hx
      have hd := lift_exps_declared_values (es := es)
        (fun x hm t a k g m b r s d n ds u h =>
          all _ ih x hm t a k g m b r s d n ds u ⟨h.1,.inr h.2⟩)
        _ _ _ _ _ _ _ _ _ _ _ _ ⟨he,hx⟩
      intro P lit fn ident con
      apply con
      clear hx hh
      induction args with
      | nil => trivial
      | cons a args hi => exact ⟨hd.1 P lit fn ident con,hi hd.2⟩
    · exact emit _ _ _ _ _ _ hv
  · rintro e ty ih t tree l f m b r s d n ds u ⟨ha,hh⟩
    rw [annotate_exp] at ha
    exact ih _ _ _ _ _ _ _ _ _ _ _ _ ⟨ha,hh⟩
  · rintro e loc ih t tree l f m b r s d n ds u ⟨ha,hh⟩
    rw [annotate_exp] at ha
    exact ih _ _ _ _ _ _ _ _ _ _ _ _ ⟨ha,hh⟩

/- HOL4: annotate_exps t es = (trees,limit,captures) ∧ EVERY tree_value trees ∧
  check_exp_constructors env.c (Con cn es) ∧
  lift_exps LiftFunctions bound ren st trees = (arguments,n1,ds1,used1) ∧
  lift_global_decs (REVERSE ds1) base env ⇒
  ∃v. lift_pure_value env (Con cn arguments) v ∧
    check_exp_constructors env.c (Con cn arguments) -/
theorem lift_emitted_con_pure : annotate_exps t es = (trees,limit,captures) ∧ EVERY tree_value trees ∧
  check_exp_constructors env.c (Con cn es) ∧
  lift_exps LiftFunctions bound ren st trees = (arguments,n1,ds1,used1) ∧
  lift_global_decs (REVERSE ds1) base env →
  ∃ v, lift_pure_value env (Con cn arguments) v ∧ check_exp_constructors env.c (Con cn arguments) := by
  rintro ⟨ha,hv,hc,hl,hg⟩
  have he : annotate_exp t (Con cn es) = (Lift (Con cn es) captures (EVERY tree_value trees) trees,limit,captures) := by
    rw [annotate_exp,ha]
  have hd : lower_exp LiftFunctions bound ren st (Lift (Con cn es) captures (EVERY tree_value trees) trees) =
      (Con cn arguments,n1,ds1,used1) := by rw [lower_exp,hl]
  have ht := annotate_constructors.1 _ _ _ _ _ _ ⟨he,hc⟩
  have hc' := lift_exp_constructors.2.1 _ _ _ _ _ _ _ _ ⟨hd,ht⟩
  have hconst := annotate_value_sound.1 _ _ _ _ _ ⟨he,hv⟩
  have hdec := lift_constant_declared_value _ hconst _ _ _ _ _ _ _ _ _ _ _ _ ⟨he,.inl hd⟩
  obtain ⟨x,hx⟩ := value_ready_pure _ _ (lift_declared_value_ready _ _ hdec _ _ ⟨hg,hc'⟩)
  exact ⟨x,hx,hc'⟩

/- HOL4: MAP FST bindings = (names:mlstring list) ∧
  (∀(id:(mlstring,mlstring) id).
    (∀name. id = Short name ⇒ name ∈ fvs DIFF set names) ⇒
    nsLookup globals id = nsLookup globals' id) ⇒
  ∀(id:(mlstring,mlstring) id).
    (∀name. id = Short name ⇒ name ∈ fvs) ⇒
    nsLookup (nsBindList bindings globals) id =
      nsLookup (nsBindList bindings globals') id -/
theorem lift_bound_lookup : MAP Prod.fst bindings = names ∧
  (∀ id, (∀ name, id = Short name → name ∈ DIFF fvs (LIST_TO_SET names)) →
    nsLookup globals id = nsLookup globals' id) →
  ∀ id, (∀ name, id = Short name → name ∈ fvs) →
    nsLookup (nsBindList bindings globals) id = nsLookup (nsBindList bindings globals') id := by
  rintro ⟨rfl,h⟩ i hi
  cases i with
  | Long m i =>
    rw [namespaceProps.nsBindList_long_lookup,namespaceProps.nsBindList_long_lookup]
    exact h _ (by simp)
  | Short x =>
    rw [namespaceProps.nsBindList_short_lookup,namespaceProps.nsBindList_short_lookup]
    cases he : ALOOKUP bindings x with
    | some => rfl
    | none =>
      have hn : ¬ MEM x (MAP Prod.fst bindings) := by
        clear h
        induction bindings with
        | nil => simp
        | cons p bs ih =>
          rcases p with ⟨a,v⟩
          simp only [ALOOKUP] at he
          split at he
          · cases he
          · rename_i ha
            exact fun hm => (List.mem_cons.mp hm).elim (Ne.symm ha) (ih he)
      exact h _ (by intro y hy; cases hy; exact ⟨hi _ rfl,hn⟩)

/- HOL4: annotate_pes t ((pattern,body)::pes) = (trees,limit,captures) ∧
  annotate_exp t body = (body_tree,body_limit,body_captures) ∧
  annotate_pes t pes = (tail_trees,tail_limit,tail_captures) ⇒
  trees = body_tree::tail_trees ∧
  limit = MAX (bump_pat body_limit pattern) tail_limit ∧
  captures = FUNION (delete_all (pat_bindings pattern) body_captures) tail_captures -/
theorem annotate_pes_cons_shape : annotate_pes t ((pattern,body)::pes) = (trees,limit,captures) ∧
  annotate_exp t body = (body_tree,body_limit,body_captures) ∧
  annotate_pes t pes = (tail_trees,tail_limit,tail_captures) →
  trees = body_tree::tail_trees ∧ limit = max (bump_pat body_limit pattern) tail_limit ∧
  captures = FUNION (delete_all (pat_bindings pattern) body_captures) tail_captures := by
  rintro ⟨h,ha,hb⟩
  rw [annotate_pes,ha,hb] at h
  cases h
  exact ⟨rfl,rfl,rfl⟩

/- HOL4: lift_exp_sim (:'ffi) clock D body ⇒
  annotate_exp [] body = (tree,limit,captures) ∧ source_dce$no_Open body ∧
  check_exp_constructors base.c body ∧ limit ≤ n ∧ lift_state_fresh (n,ds,used) ∧
  EVERY (λname. bump name 0 ≤ n) names ∧ lift_global_decs (REVERSE ds) base initial ∧
  (∀name renamed. FLOOKUP ren name = SOME renamed ∧ renamed ≠ name ⇒
    ∀original. original ∈ exp_names body ∨ MEM original names ⇒ renamed ≠ original) ∧
  lift_exp mode (bind_all names bound) (delete_all names ren) (n,ds,used) tree =
    (compiled,n1,ds1,used1) ⇒
  ∃final.
    lift_global_decs (REVERSE ds1) base final ∧
    ∀source locals.
      lift_scope lift_runtime_rel (delete_all names captures) bound ren (n,ds,used)
        source initial locals ⇒
      lift_scope lift_runtime_rel (delete_all names captures) bound ren (n1,ds1,used1)
        source final locals ∧
      ∀bindings bindings'.
        MAP FST bindings = names ∧
        LIST_REL (λ(x,v) (y,w). x = y ∧ lift_runtime_rel v w) bindings bindings' ⇒
        lift_scope lift_runtime_rel captures (bind_all names bound) (delete_all names ren)
          (n1,ds1,used1) (source with v := nsBindList bindings source.v) final
          (bindings' ++ locals) ∧
        ∀(s:'ffi evalSem$state) s' target.
          s.clock ≤ clock ∧ lift_state_rel lift_runtime_rel D s s' ∧ target.c = final.c ∧
          (∀id. (∀name. id = Short name ⇒ name ∈ exp_free_names compiled) ⇒
            nsLookup target.v id = nsLookup
              (nsBindList (bindings' ++ locals) final.v) id) ⇒
          lift_eval_refinement lift_runtime_rel D (LIST_REL lift_runtime_rel)
            (evaluate s (source with v := nsBindList bindings source.v) [body])
            (evaluate s' target [compiled]) -/
def lift_exp_sim_run {φ : Type} (clock : Nat) (D : DR) (e : exp)
    (run : lift_mode → Names → Ren → St → lift_tree → exp × St → Prop) :=
  ∀ tree k f mode b r n ds u d m ys w (base init : EnvV),
    annotate_exp [] e = (tree,k,f) ∧ source_dce.no_Open e ∧
    check_exp_constructors base.c e ∧ k ≤ n ∧ lift_state_fresh (n,ds,u) ∧
    lift_global_decs (REVERSE ds) base init ∧
    (∀ x y, FLOOKUP r x = some y ∧ y ≠ x → ∀ z, exp_names e z → y ≠ z) ∧
    run mode b r (n,ds,u) tree (d,m,ys,w) →
    ∃ last, lift_global_decs (REVERSE ys) base last ∧
      ∀ a ls, lift_scope lift_runtime_rel f b r (n,ds,u) a init ls →
        lift_scope lift_runtime_rel f b r (m,ys,w) a last ls ∧
        ∀ (s t : state φ) (g : EnvV), s.clock ≤ clock ∧
          lift_state_rel lift_runtime_rel D s t ∧ g.c = last.c ∧
          (∀ i, (∀ x, i = Short x → exp_free_names d x) →
            nsLookup g.v i = nsLookup (nsBindList ls last.v) i) →
          lift_eval_refinement lift_runtime_rel D (LIST_REL lift_runtime_rel)
            (evalSem.evaluate s a [e]) (evalSem.evaluate t g [d])

theorem lift_exp_sim_routes {φ : Type} (clock : Nat) (D : DR) (body : exp) :
  lift_exp_sim (φ := φ) (itself.the_value : itself φ) clock D body →
  lift_exp_sim_run (φ := φ) clock D body
      (fun mode b r st tree out => lower_exp mode b r st tree = out) ∧
    lift_exp_sim_run (φ := φ) clock D body
      (fun mode b r st tree out => lift_exp mode b r st tree = out) := by
  intro h
  constructor
  · rintro a k f m b r n ds u d j ys w base ini ⟨ha,ho,hc,hl,hf,hg,hr,he⟩
    exact h a k f m b r n ds u d j ys w base ini ⟨ha,ho,hc,hl,hf,hg,hr,Or.inl he⟩
  · rintro a k f m b r n ds u d j ys w base ini ⟨ha,ho,hc,hl,hf,hg,hr,he⟩
    exact h a k f m b r n ds u d j ys w base ini ⟨ha,ho,hc,hl,hf,hg,hr,Or.inr he⟩

/- HOL4: lift_exp_sim (:'ffi) clock D body ⇒
  annotate_exp [] body = (tree,limit,captures) ∧ source_dce$no_Open body ∧
  check_exp_constructors base.c body ∧ limit ≤ n ∧ lift_state_fresh (n,ds,used) ∧
  EVERY (λname. bump name 0 ≤ n) names ∧ lift_global_decs (REVERSE ds) base initial ∧
  (∀name renamed. FLOOKUP ren name = SOME renamed ∧ renamed ≠ name ⇒
    ∀original. original ∈ exp_names body ∨ MEM original names ⇒ renamed ≠ original) ∧
  lift_exp mode (bind_all names bound) (delete_all names ren) (n,ds,used) tree =
    (compiled,n1,ds1,used1) ⇒
  ∃final.
    lift_global_decs (REVERSE ds1) base final ∧
    ∀source locals.
      lift_scope lift_runtime_rel (delete_all names captures) bound ren (n,ds,used)
        source initial locals ⇒
      lift_scope lift_runtime_rel (delete_all names captures) bound ren (n1,ds1,used1)
        source final locals ∧
      ∀bindings bindings'.
        MAP FST bindings = names ∧
        LIST_REL (λ(x,v) (y,w). x = y ∧ lift_runtime_rel v w) bindings bindings' ⇒
        lift_scope lift_runtime_rel captures (bind_all names bound) (delete_all names ren)
          (n1,ds1,used1) (source with v := nsBindList bindings source.v) final
          (bindings' ++ locals) ∧
        ∀(s:'ffi evalSem$state) s' target.
          s.clock ≤ clock ∧ lift_state_rel lift_runtime_rel D s s' ∧ target.c = final.c ∧
          (∀id. (∀name. id = Short name ⇒ name ∈ exp_free_names compiled) ⇒
            nsLookup target.v id = nsLookup
              (nsBindList (bindings' ++ locals) final.v) id) ⇒
          lift_eval_refinement lift_runtime_rel D (LIST_REL lift_runtime_rel)
            (evaluate s (source with v := nsBindList bindings source.v) [body])
            (evaluate s' target [compiled]) -/
theorem lift_exp_sim_lift {φ : Type} (clock : Nat) (D : DR) (body : exp) :
  lift_exp_sim (φ := φ) (itself.the_value : itself φ) clock D body →
  lift_exp_sim_run (φ := φ) clock D body
    (fun mode b r st tree out => lift_exp mode b r st tree = out) := by
  exact fun h => (lift_exp_sim_routes clock D body h).2

theorem _root_.Aux.M8PartA.union_dom {f g : Names} {x : mlstring} :
    FDOM (FUNION f g) x ↔ FDOM f x ∨ FDOM g x := by
  cases h : f.look x <;> simp [FDOM,FUNION,h]

theorem _root_.Aux.M8PartA.ren_lookup {names : List varN} {ren : Ren} {x y : varN}
    (h : FLOOKUP (delete_all names ren) x = some y) : FLOOKUP ren x = some y := by
  rw [delete_all_lookup] at h
  split at h
  · cases h
  · exact h

theorem _root_.Aux.M8PartA.protect {R : VR} {names : List varN} {g bound : Names} {ren : Ren} {n : Nat}
    {ds : List dec} {used u2 : Names} {source : EnvV} {initial : EnvV} {locals : List (varN × v)} {d : exp}
    (hs : lift_scope R (delete_all names g) bound ren (n,ds,used) source initial locals)
    (hu : SUBSET (FDOM used) (FDOM u2))
    (hf : SUBSET (exp_free_names d) (UNION (lift_renamed_names (delete_all names ren) (FDOM g)) (FDOM u2)))
    {z : varN} (hz : exp_free_names d z) (hn : z ∉ names) : FDOM u2 z ∨ IS_SOME (ALOOKUP locals z) := by
  rcases hf z hz with ⟨y,hy,hr⟩|h
  · by_cases hm : y ∈ names
    · rw [rename_var_delete_all,if_pos hm] at hr
      cases hr
      exact absurd hm hn
    · rw [Aux.M8PartA.ren_delete hm] at hr
      exact (lift_scope_captures_protected hs y z ⟨Aux.M8PartA.dom_delete.mpr ⟨hy,hm⟩,hr⟩).imp (hu z) id
  · exact .inl h

theorem _root_.Aux.M8PartA.exps_one {t : List mlstring} {e : exp} {a : lift_tree} {n : Nat} {s : Names}
    (h : annotate_exp t e = (a,n,s)) : annotate_exps t [e] = ([a],n,s) := by
  rw [annotate_exps,h]
  simp

theorem _root_.Aux.M8PartA.exps_cons {t : List mlstring} {e : exp} {es : List exp} {a : lift_tree} {xs : List lift_tree}
    {n m : Nat} {s u : Names} (h : annotate_exp t e = (a,n,s)) (k : annotate_exps t es = (xs,m,u)) :
    annotate_exps t (e::es) = (a::xs,max n m,FUNION s u) := by
  by_cases hn : es = []
  · subst es
    rw [annotate_exps] at k
    cases k
    have hu : FUNION s str_empty = s := by
      apply Aux.M8PartA.fmap_ext
      intro x
      cases hh : s.look x <;> simp [FUNION,FLOOKUP,str_empty,FEMPTY,hh]
    rw [Aux.M8PartA.exps_one h,hu]
    simp
  · rw [annotate_exps,h]
    simp only [if_neg hn,k]

theorem _root_.Aux.M8PartA.every_and {α : Type} {P Q : α → Prop} {xs : List α} (h : EVERY P xs) (k : EVERY Q xs) :
    EVERY (fun x => P x ∧ Q x) xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact ⟨⟨h.1,k.1⟩,ih h.2 k.2⟩

theorem _root_.Aux.M8PartA.disj_intro {s t : set varN} (h : ∀ x, s x → ¬ t x) : DISJOINT s t :=
  funext fun x => propext ⟨fun hh => h x hh.1 hh.2,False.elim⟩

theorem _root_.Aux.M8PartA.route {m : lift_mode} {b : Names} {r : Ren} {s : St} {e : exp} {f : Names}
    {cs : List lift_tree} {z : exp × St}
    (h : lower_exp m b r s (Lift e f False cs) = z ∨ lift_exp m b r s (Lift e f False cs) = z) :
    lower_exp m b r s (Lift e f False cs) = z :=
  h.elim id (fun h => by rwa [lift_exp,if_neg (by simp)] at h)

theorem _root_.Aux.M8PartA.choose_shape {b : Names} {x y : varN} {n : Nat} {ds : List dec} {u : Names} {t : St}
    (h : choose_name b x (n,ds,u) = (y,t)) : y = x ∨ y = make_name n := by
  simp only [choose_name] at h
  split at h <;> cases h
  · exact .inl rfl
  · exact .inr rfl

theorem _root_.Aux.M8PartA.fun_value : ∀ (e : exp) (t : List mlstring) (a : lift_tree) (n : Nat) (f : Names),
    annotate_exp t e = (a,n,f) → is_Fun (tree_exp a) → tree_value a ∧ tree_fvs a = f
  | Tannot e _,t,a,n,f,h,hf => Aux.M8PartA.fun_value e t a n f (by rwa [annotate_exp] at h) hf
  | Lannot e _,t,a,n,f,h,hf => Aux.M8PartA.fun_value e t a n f (by rwa [annotate_exp] at h) hf
  | Fun x e,t,a,n,f,h,hf => by
    simp only [annotate_exp,Prod.mk.injEq] at h
    rw [← h.1,← h.2.2]
    exact ⟨trivial,rfl⟩
  | Lit _,t,a,n,f,h,hf => by
    simp only [annotate_exp,Prod.mk.injEq] at h
    rw [← h.1] at hf
    exact hf.elim
  | Con _ _,t,a,n,f,h,hf => by
    simp only [annotate_exp,Prod.mk.injEq] at h
    rw [← h.1] at hf
    exact hf.elim
  | Letrec _ _,t,a,n,f,h,hf => by
    simp only [annotate_exp,Prod.mk.injEq] at h
    rw [← h.1] at hf
    exact hf.elim
  | Ident i,t,a,n,f,h,hf => by
    cases i <;> simp only [annotate_exp,Prod.mk.injEq] at h <;> rw [← h.1] at hf <;> exact hf.elim
  | App _ _,t,a,n,f,h,hf => by
    simp only [annotate_exp,Prod.mk.injEq] at h
    rw [← h.1] at hf
    exact hf.elim
  | Log _ _ _,t,a,n,f,h,hf => by
    simp only [annotate_exp,Prod.mk.injEq] at h
    rw [← h.1] at hf
    exact hf.elim
  | If _ _ _,t,a,n,f,h,hf => by
    simp only [annotate_exp,Prod.mk.injEq] at h
    rw [← h.1] at hf
    exact hf.elim
  | Let _ _ _,t,a,n,f,h,hf => by
    simp only [annotate_exp,Prod.mk.injEq] at h
    rw [← h.1] at hf
    exact hf.elim
  | Raise _,t,a,n,f,h,hf => by
    simp only [annotate_exp,Prod.mk.injEq] at h
    rw [← h.1] at hf
    exact hf.elim
  | Mat _ _,t,a,n,f,h,hf => by
    simp only [annotate_exp,Prod.mk.injEq] at h
    rw [← h.1] at hf
    exact hf.elim
  | Handle _ _,t,a,n,f,h,hf => by
    simp only [annotate_exp,Prod.mk.injEq] at h
    rw [← h.1] at hf
    exact hf.elim
  | Assert _ _,t,a,n,f,h,hf => by
    simp only [annotate_exp,Prod.mk.injEq] at h
    rw [← h.1] at hf
    exact hf.elim
  | Open _ _,t,a,n,f,h,hf => by
    simp only [annotate_exp,Prod.mk.injEq] at h
    rw [← h.1] at hf
    exact hf.elim
termination_by e => sizeOf e

/- HOL4: lift_exp_sim (:'ffi) clock D body ⇒
  annotate_exp [] body = (tree,limit,captures) ∧ source_dce$no_Open body ∧
  check_exp_constructors base.c body ∧ limit ≤ n ∧ lift_state_fresh (n,ds,used) ∧
  EVERY (λname. bump name 0 ≤ n) names ∧ lift_global_decs (REVERSE ds) base initial ∧
  (∀name renamed. FLOOKUP ren name = SOME renamed ∧ renamed ≠ name ⇒
    ∀original. original ∈ exp_names body ∨ MEM original names ⇒ renamed ≠ original) ∧
  lift_exp mode (bind_all names bound) (delete_all names ren) (n,ds,used) tree =
    (compiled,n1,ds1,used1) ⇒
  ∃final.
    lift_global_decs (REVERSE ds1) base final ∧
    ∀source locals.
      lift_scope lift_runtime_rel (delete_all names captures) bound ren (n,ds,used)
        source initial locals ⇒
      lift_scope lift_runtime_rel (delete_all names captures) bound ren (n1,ds1,used1)
        source final locals ∧
      ∀bindings bindings'.
        MAP FST bindings = names ∧
        LIST_REL (λ(x,v) (y,w). x = y ∧ lift_runtime_rel v w) bindings bindings' ⇒
        lift_scope lift_runtime_rel captures (bind_all names bound) (delete_all names ren)
          (n1,ds1,used1) (source with v := nsBindList bindings source.v) final
          (bindings' ++ locals) ∧
        ∀(s:'ffi evalSem$state) s' target.
          s.clock ≤ clock ∧ lift_state_rel lift_runtime_rel D s s' ∧ target.c = final.c ∧
          (∀id. (∀name. id = Short name ⇒ name ∈ exp_free_names compiled) ⇒
            nsLookup target.v id = nsLookup
              (nsBindList (bindings' ++ locals) final.v) id) ⇒
          lift_eval_refinement lift_runtime_rel D (LIST_REL lift_runtime_rel)
            (evaluate s (source with v := nsBindList bindings source.v) [body])
            (evaluate s' target [compiled]) -/
theorem lift_bound_exp_simulation {φ : Type} (clock : Nat) (D : DR) (body : exp) :
  lift_exp_sim (φ := φ) (itself.the_value : itself φ) clock D body →
  annotate_exp [] body = (tree,limit,captures) ∧ source_dce.no_Open body ∧
  check_exp_constructors base.c body ∧ limit ≤ n ∧ lift_state_fresh (n,ds,used) ∧
  EVERY (fun name => bump name 0 ≤ n) names ∧
  lift_global_decs (REVERSE ds) base initial ∧
  (∀ name renamed, FLOOKUP ren name = some renamed ∧ renamed ≠ name →
    ∀ original, exp_names body original ∨ MEM original names → renamed ≠ original) ∧
  lift_exp mode (bind_all names bound) (delete_all names ren) (n,ds,used) tree =
    (compiled,n1,ds1,used1) →
  ∃ final, lift_global_decs (REVERSE ds1) base final ∧
    ∀ source locals,
      lift_scope lift_runtime_rel (delete_all names captures) bound ren (n,ds,used)
        source initial locals →
      lift_scope lift_runtime_rel (delete_all names captures) bound ren (n1,ds1,used1)
        source final locals ∧
      ∀ bindings bindings',
        bindings.map Prod.fst = names ∧
        LIST_REL (fun x y => x.1 = y.1 ∧ lift_runtime_rel x.2 y.2) bindings bindings' →
        lift_scope lift_runtime_rel captures (bind_all names bound) (delete_all names ren)
          (n1,ds1,used1) {source with v := nsBindList bindings source.v} final
          (bindings' ++ locals) ∧
        ∀ (s s' : evalSem.state φ) target,
          s.clock ≤ clock ∧ lift_state_rel lift_runtime_rel D s s' ∧ target.c = final.c ∧
          (∀ id, (∀ name, id = Short name → exp_free_names compiled name) →
            nsLookup target.v id = nsLookup (nsBindList (bindings' ++ locals) final.v) id) →
          lift_eval_refinement lift_runtime_rel D (LIST_REL lift_runtime_rel)
            (evalSem.evaluate s {source with v := nsBindList bindings source.v} [body])
            (evalSem.evaluate s' target [compiled]) := by
  rintro h ⟨ha,ho,hc,hl,hf,hb,hg,hr,he⟩
  obtain ⟨last,hlast,hk⟩ := h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨ha,ho,hc,hl,hf,hg,
    fun x y hx z hz => hr x y ⟨Aux.M8PartA.ren_lookup hx.1,hx.2⟩ z (.inl hz),.inr he⟩
  obtain ⟨_,hx,hd,_⟩ := lift_annotated_state_properties ⟨ha,ho,hl,hf,.inr he⟩
  refine ⟨last,hlast,fun source locals hs => ⟨lift_scope_decs_avoid ⟨hs,hx,hd,hg,hlast⟩,?_⟩⟩
  rintro bs bs' ⟨hn,hbs⟩
  have hcond : ∀ x y, FDOM captures x ∧ ¬ MEM x names ∧ MEM y names →
      rename_var ren (Short x) ≠ (Short y : IdN) := by
    rintro x y ⟨_,hx,hy⟩ hxy
    simp only [rename_var] at hxy
    cases hh : FLOOKUP ren x <;> rw [hh] at hxy <;> cases hxy
    · exact hx hy
    · rename_i z
      have hy : MEM z names := hy
      exact hr x z ⟨hh,fun h => hx (h ▸ hy)⟩ z (.inr hy) rfl
  exact hk _ _ (lift_scope_bindings _ names captures bound ren n ds used bs bs' source initial locals
    ⟨hs,hn,hbs,hb,hcond⟩)

/- HOL4: ∀funs trees limit captures fs bound ren n ds used compiled n1 ds1 used1 base initial.
    (∀f x e. MEM (f,x,e) funs ⇒ lift_exp_sim (:'ffi) clock D e) ∧
    annotate_funs [] funs = (trees,limit,captures) ∧ MAP SND fs = MAP (FST o SND) funs ∧
    EVERY (λ(f,x,e). source_dce$no_Open e ∧ check_exp_constructors base.c e) funs ∧
    limit ≤ n ∧ lift_state_fresh (n,ds,used) ∧ lift_global_decs (REVERSE ds) base initial ∧
    (∀name renamed. FLOOKUP ren name = SOME renamed ∧ renamed ≠ name ⇒
      renamed ∉ exp_names_funs funs) ∧
    lift_funs bound ren (n,ds,used) fs trees = (compiled,n1,ds1,used1) ⇒
    ∃final. lift_global_decs (REVERSE ds1) base final -/
theorem lift_funs_global_decs {φ : Type} (clock : Nat) (D : DR) : ∀ funs trees limit captures fs bound ren n ds used compiled n1 ds1 used1 base initial,
  (∀ f x e, (f,x,e) ∈ funs → lift_exp_sim (φ := φ) (itself.the_value : itself φ) clock D e) ∧
  annotate_funs [] funs = (trees,limit,captures) ∧
  fs.map Prod.snd = funs.map (fun z => z.2.1) ∧
  EVERY (fun z => source_dce.no_Open z.2.2 ∧ check_exp_constructors base.c z.2.2) funs ∧
  limit ≤ n ∧ lift_state_fresh (n,ds,used) ∧
  lift_global_decs (REVERSE ds) base initial ∧
  (∀ name renamed, FLOOKUP ren name = some renamed ∧ renamed ≠ name →
    ¬ exp_names_funs funs renamed) ∧
  lift_funs bound ren (n,ds,used) fs trees = (compiled,n1,ds1,used1) →
  ∃ final, lift_global_decs (REVERSE ds1) base final := by
  intro funs
  induction funs with
  | nil =>
    rintro ts l c fs b r n ds u comp n1 ds1 u1 base ini ⟨_,ha,hfs,_,_,_,hg,_,hl⟩
    cases fs with
    | nil =>
      simp [lift_funs] at hl
      obtain ⟨_,rfl,rfl,rfl⟩ := hl
      exact ⟨ini,hg⟩
    | cons => simp at hfs
  | cons p funs ih =>
    obtain ⟨f,x,e⟩ := p
    rintro ts l c fs b r n ds u comp n1 ds1 u1 base ini ⟨hsim,ha,hfs,ho,hln,hf,hg,hr,hl⟩
    obtain ⟨a,k,g,he⟩ : ∃ a k g, annotate_exp [] e = (a,k,g) := ⟨_,_,_,rfl⟩
    obtain ⟨bs,m,w,hb⟩ : ∃ bs m w, annotate_funs [] funs = (bs,m,w) := ⟨_,_,_,rfl⟩
    rw [annotate_funs,he,hb] at ha
    cases ha
    cases fs with
    | nil => simp at hfs
    | cons q fs =>
      obtain ⟨f',x'⟩ := q
      simp only [List.map_cons,List.cons.injEq] at hfs
      rw [lift_funs_cons] at hl
      obtain ⟨d,n2,ds2,u2,hd⟩ : ∃ d n2 ds2 u2, lift_function_body b r (n,ds,u) x' a = (d,n2,ds2,u2) := ⟨_,_,_,_,rfl⟩
      obtain ⟨gs,s2,hh⟩ : ∃ gs s2, lift_funs b r (n2,ds2,u2) fs bs = (gs,s2) := ⟨_,_,rfl⟩
      simp only [hd,hh,Prod.mk.injEq] at hl
      obtain ⟨_,rfl⟩ := hl
      have hk : k ≤ n := (bump_le_imp (bump_le_imp (Nat.le_trans (Nat.le_max_left _ _) hln)).1).1
      have hx := lift_function_body_state_extends hd
      have hfr := (lift_function_body_fresh ⟨hd,annotate_tree_names_bounded.1 _ _ _ _ _ ⟨he,ho.1.1⟩,hk,hf⟩).1
      obtain ⟨last,hlast,_⟩ := hsim f x e List.mem_cons_self _ _ _ _ _ _ _ _ _ _ _ _ _ base ini
        ⟨he,ho.1.1,ho.1.2,hk,hf,hg,fun p q hp z hz hq => hr p q ⟨Aux.M8PartA.ren_lookup (names := [x']) hp.1,hp.2⟩
          (by rw [exp_names_funs,hq]; exact .inr (.inr (.inl hz))),lift_function_body_routes hd⟩
      exact ih _ _ _ fs b r n2 ds2 u2 _ _ _ _ base last
        ⟨fun f x e h => hsim f x e (List.mem_cons_of_mem _ h),hb,hfs.2,ho.2,
          Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) hln) hx.1,hfr,hlast,
          fun p q hp hq => hr p q hp (by rw [exp_names_funs]; exact .inr (.inr (.inr hq))),hh⟩

/- HOL4: LIST_REL (λ(pattern,body) (pattern',body'). pattern = pattern' ∧
    ∀(t:'ffi evalSem$state) t' bindings bindings'.
      t.clock ≤ clock ∧ lift_state_rel lift_runtime_rel D t t' ∧
      MAP FST bindings = pat_bindings pattern ∧
      LIST_REL (λ(x,v) (y,w). x = y ∧ lift_runtime_rel v w) bindings bindings' ⇒
      lift_eval_refinement lift_runtime_rel D (LIST_REL lift_runtime_rel)
        (evaluate t (source with v := nsBindList bindings source.v) [body])
        (evaluate t' (target with v := nsBindList bindings' target.v) [body']))
    pes compiled ∧
  (s:'ffi evalSem$state).clock ≤ clock ∧ source.c = target.c ∧
  lift_state_rel lift_runtime_rel D s s' ∧
  lift_runtime_rel value value' ∧ lift_runtime_rel err err' ⇒
  lift_eval_refinement lift_runtime_rel D (LIST_REL lift_runtime_rel)
    (evaluate_match s source value pes err)
    (evaluate_match s' target value' compiled err') -/
theorem lift_runtime_evaluate_match_refinement {φ : Type} (s s' : evalSem.state φ) :
  LIST_REL (fun x y => x.1 = y.1 ∧
    ∀ (t t' : evalSem.state φ) bindings bindings',
      t.clock ≤ clock ∧ lift_state_rel lift_runtime_rel D t t' ∧
      bindings.map Prod.fst = pat_bindings x.1 ∧
      LIST_REL (fun a b => a.1 = b.1 ∧ lift_runtime_rel a.2 b.2) bindings bindings' →
      lift_eval_refinement lift_runtime_rel D (LIST_REL lift_runtime_rel)
        (evalSem.evaluate t {source with v := nsBindList bindings source.v} [x.2])
        (evalSem.evaluate t' {target with v := nsBindList bindings' target.v} [y.2])) pes compiled ∧
  s.clock ≤ clock ∧ source.c = target.c ∧
  lift_state_rel lift_runtime_rel D s s' ∧ lift_runtime_rel value value' ∧ lift_runtime_rel err err' →
  lift_eval_refinement lift_runtime_rel D (LIST_REL lift_runtime_rel)
    (evaluate_match s source value pes err) (evaluate_match s' target value' compiled err') := by
  rintro ⟨h,hc,he,hs,hv,hr⟩
  have main := lift_evaluate_match_list_refinement (lift_closure_certificate lift_runtime_rel) (lift_runtime_env lift_runtime_rel)
    D s s' source target pes compiled value value' err err'
  rw [lift_runtime_rel_value_rel] at main
  apply main
  refine ⟨?_,he,hs,hv,hr⟩
  apply Aux.LIST_REL_mono _ _ _ _ _ h
  rintro ⟨p,e⟩ ⟨q,f⟩ ⟨hp,hk⟩
  refine ⟨hp,?_⟩
  rintro t t' bs ds ⟨ht,hn,hu,hb⟩
  rw [namespaceProps.nsAppend_to_nsBindList,namespaceProps.nsAppend_to_nsBindList]
  exact hk _ _ _ _ ⟨Nat.le_trans ht hc,hu,hn,hb⟩

/- HOL4: ∀pes.
    (∀pattern body. MEM (pattern,body) pes ⇒ lift_exp_sim (:'ffi) clock D body) ⇒
    ∀trees limit captures mode bound ren n ds used compiled n1 ds1 used1 base initial.
      annotate_pes [] pes = (trees,limit,captures) ∧
      EVERY (λ(p,body). source_dce$no_Open body ∧ check_exp_constructors base.c body) pes ∧
      limit ≤ n ∧ lift_state_fresh (n,ds,used) ∧
      lift_global_decs (REVERSE ds) base initial ∧
      (∀name renamed. FLOOKUP ren name = SOME renamed ∧ renamed ≠ name ⇒
        ∀original. original ∈ exp_names_pes pes ⇒ renamed ≠ original) ∧
      lift_pes mode bound ren (n,ds,used) (MAP FST pes) trees =
        (compiled,n1,ds1,used1) ⇒
      ∃final.
        lift_global_decs (REVERSE ds1) base final ∧
        ∀source locals.
          lift_scope lift_runtime_rel captures bound ren (n,ds,used) source initial locals ⇒
          lift_scope lift_runtime_rel captures bound ren (n1,ds1,used1) source final locals ∧
          ∀target.
            target.c = final.c ∧
            (∀id. (∀name. id = Short name ⇒ name ∈ exp_free_names_pes compiled) ⇒
              nsLookup target.v id = nsLookup (nsBindList locals final.v) id) ⇒
            LIST_REL (λ(pattern,body) (pattern',body'). pattern = pattern' ∧
              ∀(state:'ffi evalSem$state) state' bindings bindings'.
                state.clock ≤ clock ∧ lift_state_rel lift_runtime_rel D state state' ∧
                MAP FST bindings = pat_bindings pattern ∧
                LIST_REL (λ(x,v) (y,w). x = y ∧ lift_runtime_rel v w) bindings bindings' ⇒
                lift_eval_refinement lift_runtime_rel D (LIST_REL lift_runtime_rel)
                  (evaluate state (source with v := nsBindList bindings source.v) [body])
                  (evaluate state' (target with v := nsBindList bindings' target.v) [body']))
              pes compiled -/
theorem lift_pes_simulation {φ : Type} (clock : Nat) (D : DR) (pes : Rows) :
  (∀ pattern body, (pattern,body) ∈ pes → lift_exp_sim (φ := φ) (itself.the_value : itself φ) clock D body) →
  ∀ trees limit captures mode bound ren n ds used compiled n1 ds1 used1 base initial,
    annotate_pes [] pes = (trees,limit,captures) ∧
    EVERY (fun z => source_dce.no_Open z.2 ∧ check_exp_constructors base.c z.2) pes ∧
    limit ≤ n ∧ lift_state_fresh (n,ds,used) ∧
    lift_global_decs (REVERSE ds) base initial ∧
    (∀ name renamed, FLOOKUP ren name = some renamed ∧ renamed ≠ name →
      ∀ original, original ∈ exp_names_pes pes → renamed ≠ original) ∧
    lift_pes mode bound ren (n,ds,used) (pes.map Prod.fst) trees =
      (compiled,n1,ds1,used1) →
    ∃ final, lift_global_decs (REVERSE ds1) base final ∧
      ∀ (source : EnvV) (locals : List (varN × v)),
        lift_scope lift_runtime_rel captures bound ren (n,ds,used) source initial locals →
        lift_scope lift_runtime_rel captures bound ren (n1,ds1,used1) source final locals ∧
        ∀ (target : EnvV),
          target.c = final.c ∧
          (∀ id, (∀ name, id = Short name → name ∈ exp_free_names_pes compiled) →
            nsLookup target.v id = nsLookup (nsBindList locals final.v) id) →
          LIST_REL (fun x y => x.1 = y.1 ∧
            ∀ (state state' : evalSem.state φ) (bindings bindings' : List (varN × v)),
              state.clock ≤ clock ∧ lift_state_rel lift_runtime_rel D state state' ∧
              bindings.map Prod.fst = pat_bindings x.1 ∧
              LIST_REL (fun a b => a.1 = b.1 ∧ lift_runtime_rel a.2 b.2) bindings bindings' →
              lift_eval_refinement lift_runtime_rel D (LIST_REL lift_runtime_rel)
                (evaluate state {source with v := nsBindList bindings source.v} [x.2])
                (evaluate state' {target with v := nsBindList bindings' target.v} [y.2])) pes compiled := by
  induction pes with
  | nil =>
    rintro _ ts l c mode b r n ds u comp n1 ds1 u1 base ini ⟨ha,_,_,_,hg,_,hl⟩
    simp [lift_pes] at hl
    obtain ⟨rfl,rfl,rfl,rfl⟩ := hl
    exact ⟨ini,hg,fun a ls hs => ⟨hs,fun _ _ => trivial⟩⟩
  | cons q ps ih =>
    rintro hsim ts l c mode b r n ds u comp n1 ds1 u1 base ini ⟨ha,ho,hln,hf,hg,hr,hl⟩
    obtain ⟨p,e⟩ := q
    obtain ⟨a,k,g,he⟩ : ∃ a k g, annotate_exp [] e = (a,k,g) := ⟨_,_,_,rfl⟩
    obtain ⟨bs,m,w,hb⟩ : ∃ bs m w, annotate_pes [] ps = (bs,m,w) := ⟨_,_,_,rfl⟩
    rw [annotate_pes,he,hb] at ha
    cases ha
    obtain ⟨d,n2,ds2,u2,hd⟩ : ∃ d n2 ds2 u2, lift_exp mode (bind_all (pat_bindings p) b)
      (delete_all (pat_bindings p) r) (n,ds,u) a = (d,n2,ds2,u2) := ⟨_,_,_,_,rfl⟩
    obtain ⟨gs,s2,hh⟩ : ∃ gs s2, lift_pes mode b r (n2,ds2,u2) (ps.map Prod.fst) bs = (gs,s2) := ⟨_,_,rfl⟩
    simp only [List.map_cons,lift_pes,hd,hh,Prod.mk.injEq] at hl
    obtain ⟨rfl,rfl⟩ := hl
    have h1 : bump_pat k p ≤ n := Nat.le_trans (Nat.le_max_left _ _) hln
    have hk := Nat.le_trans (bump_patterns_le.1 _ _) h1
    have hbn : EVERY (fun name => bump name 0 ≤ n) (pat_bindings p) :=
      (Aux.PartB_EVERY_iff _ _).mpr fun x hx => Nat.le_trans (bump_pattern_names.1 _ _ _ hx) h1
    obtain ⟨mid,hmid,H1⟩ := lift_bound_exp_simulation clock D e (hsim p e List.mem_cons_self)
      ⟨he,ho.1.1,ho.1.2,hk,hf,hbn,hg,fun x y hx z hz => hr x y hx z
        (by change exp_names_pes _ _; rw [exp_names_pes]; exact .inl hz.symm),hd⟩
    obtain ⟨ff,fx,fd,fn⟩ := lift_annotated_state_properties ⟨he,ho.1.1,hk,hf,.inr hd⟩
    have hm2 : m ≤ n2 := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) hln) fx.1
    obtain ⟨last,hlast,H2⟩ := ih (fun q x h => hsim q x (List.mem_cons_of_mem _ h)) _ _ _ mode b r n2 ds2 u2 _ _ _ _ base mid
      ⟨hb,ho.2,hm2,ff,hmid,fun x y hx z hz => hr x y hx z
        (by change exp_names_pes _ _; rw [exp_names_pes]; exact .inr hz),hh⟩
    have tb := annotate_tree_names_bounded.2.2.1 _ _ _ _ _ ⟨hb,Aux.M8PartA.every_mono (fun z hz => hz.1) ho.2⟩
    have tx := lift_exp_state_extends.2.2.2.1 _ _ _ _ _ _ _ _ hh
    have td := (lift_exp_fresh (limit := m)).2.2.2.1 _ _ _ _ _ _ _ _ ⟨hh,tb,hm2,ff⟩
    refine ⟨last,hlast,fun source locals hs => ?_⟩
    have s1 := lift_scope_domain_subset (captures' := delete_all (pat_bindings p) g)
      ⟨fun x hx => Aux.M8PartA.union_dom.mpr (.inl hx),hs⟩
    have sfull := lift_scope_decs_avoid ⟨hs,fx,fd,hg,hmid⟩
    have s2 := lift_scope_domain_subset (captures' := w) ⟨fun x hx => Aux.M8PartA.union_dom.mpr (.inr hx),sfull⟩
    refine ⟨lift_scope_decs_avoid ⟨sfull,tx,td.2,hmid,hlast⟩,?_⟩
    rintro target ⟨tc,tl⟩
    refine ⟨⟨rfl,?_⟩,(H2 _ _ s2).2 target ⟨tc,fun i hi => tl i (fun z hz => by
      change exp_free_names_pes _ _; rw [exp_free_names_pes]; exact .inr (hi z hz))⟩⟩
    rintro s t bs bs' ⟨hc,hst,hn,hbs⟩
    refine (((H1 _ _ s1).2 bs bs' ⟨hn,hbs⟩).2 s t _ ⟨hc,hst,?_,?_⟩)
    · exact tc.trans ((lift_global_decs_constructors _ _ _ hlast).trans (lift_global_decs_constructors _ _ _ hmid).symm)
    · intro i hi
      rw [show nsBindList (bs' ++ locals) mid.v = nsBindList bs' (nsBindList locals mid.v) by simp [nsBindList,FOLDR]]
      refine lift_bound_lookup (fvs := exp_free_names d) (names := pat_bindings p)
        ⟨(Aux.M8PartA.rel_names hbs).trans hn,fun i hi => ?_⟩ i hi
      rw [tl i (fun z hz => by change exp_free_names_pes _ _; rw [exp_free_names_pes]; exact .inl (hi z hz))]
      exact lift_state_decs_avoid_lookup ⟨td.2,hmid,hlast,
        fun z hz => Aux.M8PartA.protect s1 fx.2.1 fn (hi z hz).1 (hi z hz).2⟩

/- HOL4: lift_exp_sim (:'ffi) clock D e ∧ annotate_exp [] e = (t1,l1,c1) ∧
  source_dce$no_Open e ∧ check_exp_constructors base.c e ∧ l1 ≤ n ∧
  lift_state_fresh (n,ds,used) ∧ lift_global_decs (REVERSE ds) base initial ∧
  (∀name renamed. FLOOKUP ren name = SOME renamed ∧ renamed ≠ name ⇒
    renamed ∉ exp_names e) ∧
  lift_exp mode bound ren (n,ds,used) t1 = (r1,n2,ds2,u2) ⇒
  ∃final.
    lift_global_decs (REVERSE ds2) base final ∧ lift_state_fresh (n2,ds2,u2) ∧ n ≤ n2 ∧
    ∀c2 source locals.
      lift_scope lift_runtime_rel (FUNION c1 c2) bound ren (n,ds,used) source initial
        locals ⇒
      lift_scope lift_runtime_rel c2 bound ren (n2,ds2,u2) source final locals ∧
      ∀n1 ds1 used1 final2.
        lift_state_extends (n2,ds2,u2) (n1,ds1,used1) ∧
        lift_state_decs_avoid (n2,ds2,u2) (n1,ds1,used1) ∧
        lift_global_decs (REVERSE ds1) base final2 ⇒
        lift_scope lift_runtime_rel (FUNION c1 c2) bound ren (n1,ds1,used1) source final2
          locals ∧
        ∀target.
          target.c = final2.c ∧
          (∀id. (∀name. id = Short name ⇒ name ∈ exp_free_names r1) ⇒
            nsLookup target.v id = nsLookup (nsBindList locals final2.v) id) ⇒
          ∀(s:'ffi evalSem$state) s'.
            s.clock ≤ clock ∧ lift_state_rel lift_runtime_rel D s s' ⇒
            lift_eval_refinement lift_runtime_rel D (LIST_REL lift_runtime_rel)
              (evaluate s source [e]) (evaluate s' target [r1]) -/
theorem lift_sim_head {φ : Type} (clock : Nat) (D : DR) (e : exp) :
  lift_exp_sim (φ := φ) (itself.the_value : itself φ) clock D e ∧
  annotate_exp [] e = (t1,l1,c1) ∧ source_dce.no_Open e ∧
  check_exp_constructors base.c e ∧ l1 ≤ n ∧ lift_state_fresh (n,ds,used) ∧
  lift_global_decs (REVERSE ds) base initial ∧
  (∀ name renamed, FLOOKUP ren name = some renamed ∧ renamed ≠ name →
    renamed ∉ exp_names e) ∧
  lift_exp mode bound ren (n,ds,used) t1 = (r1,n2,ds2,u2) →
  ∃ final, lift_global_decs (REVERSE ds2) base final ∧ lift_state_fresh (n2,ds2,u2) ∧ n ≤ n2 ∧
    ∀ c2 source locals,
      lift_scope lift_runtime_rel (FUNION c1 c2) bound ren (n,ds,used) source initial locals →
      lift_scope lift_runtime_rel c2 bound ren (n2,ds2,u2) source final locals ∧
      ∀ n1 ds1 used1 final2,
        lift_state_extends (n2,ds2,u2) (n1,ds1,used1) ∧
        lift_state_decs_avoid (n2,ds2,u2) (n1,ds1,used1) ∧
        lift_global_decs (REVERSE ds1) base final2 →
        lift_scope lift_runtime_rel (FUNION c1 c2) bound ren (n1,ds1,used1) source final2 locals ∧
        ∀ target,
          target.c = final2.c ∧
          (∀ id, (∀ name, id = Short name → name ∈ exp_free_names r1) →
            nsLookup target.v id = nsLookup (nsBindList locals final2.v) id) →
          ∀ (s s' : evalSem.state φ),
            s.clock ≤ clock ∧ lift_state_rel lift_runtime_rel D s s' →
            lift_eval_refinement lift_runtime_rel D (LIST_REL lift_runtime_rel)
              (evaluate s source [e]) (evaluate s' target [r1]) := by
  rintro ⟨h,ha,ho,hc,hl,hf,hg,hr,he⟩
  obtain ⟨last,hlast,H⟩ := h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨ha,ho,hc,hl,hf,hg,
    fun x y hx z hz hy => hr x y hx (by rw [hy]; exact hz),.inr he⟩
  obtain ⟨ff,fx,fd,fn⟩ := lift_annotated_state_properties ⟨ha,ho,hl,hf,.inr he⟩
  refine ⟨last,hlast,ff,fx.1,fun c2 source locals hs => ?_⟩
  have s1 := lift_scope_domain_subset (captures' := c1) ⟨fun x hx => Aux.M8PartA.union_dom.mpr (.inl hx),hs⟩
  have sfull := lift_scope_decs_avoid ⟨hs,fx,fd,hg,hlast⟩
  refine ⟨lift_scope_domain_subset ⟨fun x hx => Aux.M8PartA.union_dom.mpr (.inr hx),sfull⟩,?_⟩
  rintro n1 ds1 u1 final2 ⟨ex,ed,eg⟩
  refine ⟨lift_scope_decs_avoid ⟨sfull,ex,ed,hlast,eg⟩,?_⟩
  rintro target ⟨tc,tl⟩ s t ⟨hcl,hst⟩
  refine (H _ _ s1).2 s t target ⟨hcl,hst,tc.trans ((lift_global_decs_constructors _ _ _ eg).trans
    (lift_global_decs_constructors _ _ _ hlast).symm),fun i hi => ?_⟩
  rw [tl i hi]
  exact lift_state_decs_avoid_lookup ⟨ed,hlast,eg,
    fun z hz => Aux.M8PartA.protect (names := []) s1 fx.2.1 fn (hi z hz) (by simp)⟩

/- HOL4: ∀es trees limit captures mode bound ren n ds used compiled n1 ds1 used1 base initial.
    (∀e. MEM e es ⇒ lift_exp_sim (:'ffi) clock D e) ∧
    annotate_exps [] es = (trees,limit,captures) ∧ EVERY source_dce$no_Open es ∧
    EVERY (check_exp_constructors base.c) es ∧
    limit ≤ n ∧ lift_state_fresh (n,ds,used) ∧ lift_global_decs (REVERSE ds) base initial ∧
    (∀name renamed. FLOOKUP ren name = SOME renamed ∧ renamed ≠ name ⇒
      ∀original. original ∈ exp_names_exps es ⇒ renamed ≠ original) ∧
    lift_exps mode bound ren (n,ds,used) trees = (compiled,n1,ds1,used1) ⇒
    ∃final.
      lift_global_decs (REVERSE ds1) base final ∧
      ∀source locals.
        lift_scope lift_runtime_rel captures bound ren (n,ds,used) source initial locals ⇒
        lift_scope lift_runtime_rel captures bound ren (n1,ds1,used1) source final locals ∧
        ∀target.
          target.c = final.c ∧
          (∀id. (∀name. id = Short name ⇒ name ∈ exp_free_names_exps compiled) ⇒
            nsLookup target.v id = nsLookup (nsBindList locals final.v) id) ⇒
          LIST_REL (λe c. ∀(s:'ffi evalSem$state) s'.
            s.clock ≤ clock ∧ lift_state_rel lift_runtime_rel D s s' ⇒
            lift_eval_refinement lift_runtime_rel D (LIST_REL lift_runtime_rel)
              (evaluate s source [e]) (evaluate s' target [c])) es compiled -/
theorem lift_exps_sim {φ : Type} (clock : Nat) (D : DR) (es : List exp) :
  (∀ e, e ∈ es → lift_exp_sim (φ := φ) (itself.the_value : itself φ) clock D e) →
  ∀ trees limit captures mode bound ren n ds used compiled n1 ds1 used1 base initial,
    annotate_exps [] es = (trees,limit,captures) ∧ EVERY source_dce.no_Open es ∧
    EVERY (check_exp_constructors base.c) es ∧ limit ≤ n ∧ lift_state_fresh (n,ds,used) ∧
    lift_global_decs (REVERSE ds) base initial ∧
    (∀ name renamed, FLOOKUP ren name = some renamed ∧ renamed ≠ name →
      ∀ original, original ∈ exp_names_exps es → renamed ≠ original) ∧
    lift_exps mode bound ren (n,ds,used) trees = (compiled,n1,ds1,used1) →
    ∃ final, lift_global_decs (REVERSE ds1) base final ∧
      ∀ source locals,
        lift_scope lift_runtime_rel captures bound ren (n,ds,used) source initial locals →
        lift_scope lift_runtime_rel captures bound ren (n1,ds1,used1) source final locals ∧
        ∀ target,
          target.c = final.c ∧
          (∀ id, (∀ name, id = Short name → name ∈ exp_free_names_exps compiled) →
            nsLookup target.v id = nsLookup (nsBindList locals final.v) id) →
          LIST_REL (fun e c => ∀ (s s' : evalSem.state φ),
            s.clock ≤ clock ∧ lift_state_rel lift_runtime_rel D s s' →
            lift_eval_refinement lift_runtime_rel D (LIST_REL lift_runtime_rel)
              (evaluate s source [e]) (evaluate s' target [c])) es compiled := by
  induction es with
  | nil =>
    rintro _ ts l c mode b r n ds u comp n1 ds1 u1 base ini ⟨ha,_,_,_,_,hg,_,hl⟩
    rw [annotate_exps] at ha
    cases ha
    rw [lift_exps] at hl
    cases hl
    exact ⟨ini,hg,fun a ls hs => ⟨hs,fun _ _ => trivial⟩⟩
  | cons e es ih =>
    rintro hsim ts l c mode b r n ds u comp n1 ds1 u1 base ini ⟨ha,ho,hc,hln,hf,hg,hr,hl⟩
    obtain ⟨a,k,g,he⟩ : ∃ a k g, annotate_exp [] e = (a,k,g) := ⟨_,_,_,rfl⟩
    obtain ⟨xs,m,w,hb⟩ : ∃ xs m w, annotate_exps [] es = (xs,m,w) := ⟨_,_,_,rfl⟩
    rw [Aux.M8PartA.exps_cons he hb] at ha
    cases ha
    obtain ⟨d,n2,ds2,u2,hd⟩ : ∃ d n2 ds2 u2, lift_exp mode b r (n,ds,u) a = (d,n2,ds2,u2) := ⟨_,_,_,_,rfl⟩
    obtain ⟨gs,s2,hh⟩ : ∃ gs s2, lift_exps mode b r (n2,ds2,u2) xs = (gs,s2) := ⟨_,_,rfl⟩
    simp only [lift_exps,hd,hh,Prod.mk.injEq] at hl
    obtain ⟨rfl,rfl⟩ := hl
    obtain ⟨mid,hmid,ff,fn,H1⟩ := lift_sim_head clock D e ⟨hsim e List.mem_cons_self,he,ho.1,hc.1,
      Nat.le_trans (Nat.le_max_left _ _) hln,hf,hg,fun x y hx hz => hr x y hx y
        (by change exp_names_exps _ _; rw [exp_names_exps]; exact .inl hz) rfl,hd⟩
    have hm2 : m ≤ n2 := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) hln) fn
    obtain ⟨last,hlast,H2⟩ := ih (fun x h => hsim x (List.mem_cons_of_mem _ h)) _ _ _ mode b r n2 ds2 u2 _ _ _ _ base mid
      ⟨hb,ho.2,hc.2,hm2,ff,hmid,fun x y hx z hz => hr x y hx z
        (by change exp_names_exps _ _; rw [exp_names_exps]; exact .inr hz),hh⟩
    have tb := annotate_tree_names_bounded.2.1 _ _ _ _ _ ⟨hb,ho.2⟩
    have tx := lift_exp_state_extends.2.2.1 _ _ _ _ _ _ _ hh
    have td := (lift_exp_fresh (limit := m)).2.2.1 _ _ _ _ _ _ _ ⟨hh,tb,hm2,ff⟩
    refine ⟨last,hlast,fun source locals hs => ?_⟩
    obtain ⟨s2,K⟩ := H1 _ _ _ hs
    obtain ⟨sfull,T⟩ := K _ _ _ _ ⟨tx,td.2,hlast⟩
    refine ⟨sfull,?_⟩
    rintro target ⟨tc,tl⟩
    exact ⟨T target ⟨tc,fun i hi => tl i (fun z hz => by
        change exp_free_names_exps _ _; rw [exp_free_names_exps]; exact .inl (hi z hz))⟩,
      (H2 _ _ s2).2 target ⟨tc,fun i hi => tl i (fun z hz => by
        change exp_free_names_exps _ _; rw [exp_free_names_exps]; exact .inr (hi z hz))⟩⟩

/- HOL4: ∀clock D e pes t1 l1 c1 bs l2 c2 n ds used initial base
    mode bound ren r1 n2 ds2 u2 rs n1 ds1 used1.
  lift_exp_sim (:'ffi) clock D e ∧
  (∀p x. MEM (p,x) pes ⇒ lift_exp_sim (:'ffi) clock D x) ∧
  annotate_exp [] e = (t1,l1,c1) ∧ annotate_pes [] pes = (bs,l2,c2) ∧
  source_dce$no_Open e ∧ check_exp_constructors base.c e ∧
  EVERY (λ(p,x). source_dce$no_Open x ∧ check_exp_constructors base.c x) pes ∧
  l1 ≤ n ∧ l2 ≤ n ∧ lift_state_fresh (n,ds,used) ∧
  lift_global_decs (REVERSE ds) base initial ∧
  (∀name renamed. FLOOKUP ren name = SOME renamed ∧ renamed ≠ name ⇒
    renamed ∉ exp_names e ∧ renamed ∉ exp_names_pes pes) ∧
  lift_exp mode bound ren (n,ds,used) t1 = (r1,n2,ds2,u2) ∧
  lift_pes mode bound ren (n2,ds2,u2) (MAP FST pes) bs = (rs,n1,ds1,used1) ⇒
  ∃final.
    lift_global_decs (REVERSE ds1) base final ∧
    ∀source locals.
      lift_scope lift_runtime_rel (FUNION c1 c2) bound ren (n,ds,used) source initial
        locals ⇒
      lift_scope lift_runtime_rel (FUNION c1 c2) bound ren (n1,ds1,used1) source final
        locals ∧
      ∀target.
        target.c = final.c ∧
        (∀id. (∀name. id = Short name ⇒
            name ∈ exp_free_names r1 ∨ name ∈ exp_free_names_pes rs) ⇒
          nsLookup target.v id = nsLookup (nsBindList locals final.v) id) ⇒
        (∀(s:'ffi evalSem$state) s'.
          s.clock ≤ clock ∧ lift_state_rel lift_runtime_rel D s s' ⇒
          lift_eval_refinement lift_runtime_rel D (LIST_REL lift_runtime_rel)
            (evaluate s source [e]) (evaluate s' target [r1])) ∧
        LIST_REL (λ(pattern,body) (pattern',body'). pattern = pattern' ∧
          ∀(state:'ffi evalSem$state) state' bindings bindings'.
            state.clock ≤ clock ∧ lift_state_rel lift_runtime_rel D state state' ∧
            MAP FST bindings = pat_bindings pattern ∧
            LIST_REL (λ(x,v) (y,w). x = y ∧ lift_runtime_rel v w) bindings bindings' ⇒
            lift_eval_refinement lift_runtime_rel D (LIST_REL lift_runtime_rel)
              (evaluate state (source with v := nsBindList bindings source.v) [body])
              (evaluate state' (target with v := nsBindList bindings' target.v) [body']))
          pes rs -/
theorem lift_exp_pes_sim {φ : Type} (clock : Nat) (D : DR) (e : exp) (pes : Rows) :
  lift_exp_sim (φ := φ) (itself.the_value : itself φ) clock D e ∧
  (∀ p x, (p,x) ∈ pes → lift_exp_sim (φ := φ) (itself.the_value : itself φ) clock D x) ∧
  annotate_exp [] e = (t1,l1,c1) ∧ annotate_pes [] pes = (bs,l2,c2) ∧
  source_dce.no_Open e ∧ check_exp_constructors base.c e ∧
  EVERY (fun z => source_dce.no_Open z.2 ∧ check_exp_constructors base.c z.2) pes ∧
  l1 ≤ n ∧ l2 ≤ n ∧ lift_state_fresh (n,ds,used) ∧
  lift_global_decs (REVERSE ds) base initial ∧
  (∀ name renamed, FLOOKUP ren name = some renamed ∧ renamed ≠ name →
    renamed ∉ exp_names e ∧ renamed ∉ exp_names_pes pes) ∧
  lift_exp mode bound ren (n,ds,used) t1 = (r1,n2,ds2,u2) ∧
  lift_pes mode bound ren (n2,ds2,u2) (pes.map Prod.fst) bs = (rs,n1,ds1,used1) →
  ∃ final, lift_global_decs (REVERSE ds1) base final ∧
    ∀ source locals,
      lift_scope lift_runtime_rel (FUNION c1 c2) bound ren (n,ds,used) source initial locals →
      lift_scope lift_runtime_rel (FUNION c1 c2) bound ren (n1,ds1,used1) source final locals ∧
      ∀ target,
        target.c = final.c ∧
        (∀ id, (∀ name, id = Short name →
          name ∈ exp_free_names r1 ∨ name ∈ exp_free_names_pes rs) →
          nsLookup target.v id = nsLookup (nsBindList locals final.v) id) →
        (∀ (s s' : evalSem.state φ),
          s.clock ≤ clock ∧ lift_state_rel lift_runtime_rel D s s' →
          lift_eval_refinement lift_runtime_rel D (LIST_REL lift_runtime_rel)
            (evaluate s source [e]) (evaluate s' target [r1])) ∧
        LIST_REL (fun x y => x.1 = y.1 ∧
          ∀ (state state' : evalSem.state φ) bindings bindings',
            state.clock ≤ clock ∧ lift_state_rel lift_runtime_rel D state state' ∧
            bindings.map Prod.fst = pat_bindings x.1 ∧
            LIST_REL (fun a b => a.1 = b.1 ∧ lift_runtime_rel a.2 b.2) bindings bindings' →
            lift_eval_refinement lift_runtime_rel D (LIST_REL lift_runtime_rel)
              (evaluate state {source with v := nsBindList bindings source.v} [x.2])
              (evaluate state' {target with v := nsBindList bindings' target.v} [y.2])) pes rs := by
  rintro ⟨hsim,hps,he,hb,ho,hc,hop,hl1,hl2,hf,hg,hr,hd,hh⟩
  obtain ⟨mid,hmid,ff,fn,H1⟩ := lift_sim_head clock D e ⟨hsim,he,ho,hc,hl1,hf,hg,fun x y hx => (hr x y hx).1,hd⟩
  have hm2 : l2 ≤ n2 := Nat.le_trans hl2 fn
  obtain ⟨last,hlast,H2⟩ := lift_pes_simulation clock D pes hps _ _ _ mode bound ren n2 ds2 u2 _ _ _ _ base mid
    ⟨hb,hop,hm2,ff,hmid,fun x y hx z hz hy => (hr x y hx).2 (by rw [hy]; exact hz),hh⟩
  have tb := annotate_tree_names_bounded.2.2.1 _ _ _ _ _ ⟨hb,Aux.M8PartA.every_mono (fun z hz => hz.1) hop⟩
  have tx := lift_exp_state_extends.2.2.2.1 _ _ _ _ _ _ _ _ hh
  have td := (lift_exp_fresh (limit := l2)).2.2.2.1 _ _ _ _ _ _ _ _ ⟨hh,tb,hm2,ff⟩
  refine ⟨last,hlast,fun source locals hs => ?_⟩
  obtain ⟨s2,K⟩ := H1 _ _ _ hs
  obtain ⟨sfull,T⟩ := K _ _ _ _ ⟨tx,td.2,hlast⟩
  refine ⟨sfull,?_⟩
  rintro target ⟨tc,tl⟩
  exact ⟨T target ⟨tc,fun i hi => tl i (fun z hz => .inl (hi z hz))⟩,
    (H2 _ _ s2).2 target ⟨tc,fun i hi => tl i (fun z hz => .inr (hi z hz))⟩⟩

/- HOL4: (∀e. MEM e es ⇒ lift_exp_sim (:'ffi) clock D e) ⇒
  ∀trees limit captures mode bound ren n ds used compiled n1 ds1 used1 base initial.
    annotate_exps [] es = (trees,limit,captures) ∧ EVERY source_dce$no_Open es ∧
    EVERY (check_exp_constructors base.c) es ∧
    limit ≤ n ∧ lift_state_fresh (n,ds,used) ∧ lift_global_decs (REVERSE ds) base initial ∧
    (∀name renamed. FLOOKUP ren name = SOME renamed ∧ renamed ≠ name ⇒
      ∀original. original ∈ exp_names_exps es ⇒ renamed ≠ original) ∧
    lift_exps mode bound ren (n,ds,used) trees = (compiled,n1,ds1,used1) ⇒
    ∃final.
      lift_global_decs (REVERSE ds1) base final ∧
      ∀source locals.
        lift_scope lift_runtime_rel captures bound ren (n,ds,used) source initial locals ⇒
        lift_scope lift_runtime_rel captures bound ren (n1,ds1,used1) source final locals ∧
        ∀(s:'ffi evalSem$state) s' target.
          s.clock ≤ clock ∧ lift_state_rel lift_runtime_rel D s s' ∧
          target.c = final.c ∧
          (∀id. (∀name. id = Short name ⇒ name ∈ exp_free_names_exps compiled) ⇒
            nsLookup target.v id = nsLookup (nsBindList locals final.v) id) ⇒
          lift_eval_refinement lift_runtime_rel D (LIST_REL lift_runtime_rel)
            (evaluate s source (REVERSE es)) (evaluate s' target (REVERSE compiled)) -/
theorem lift_exps_simulation {φ : Type} (clock : Nat) (D : DR) (es : List exp) :
  (∀ e, e ∈ es → lift_exp_sim (φ := φ) (itself.the_value : itself φ) clock D e) →
  ∀ trees limit captures mode bound ren n ds used compiled n1 ds1 used1 base initial,
    annotate_exps [] es = (trees,limit,captures) ∧ EVERY source_dce.no_Open es ∧
    EVERY (check_exp_constructors base.c) es ∧ limit ≤ n ∧ lift_state_fresh (n,ds,used) ∧
    lift_global_decs (REVERSE ds) base initial ∧
    (∀ name renamed, FLOOKUP ren name = some renamed ∧ renamed ≠ name →
      ∀ original, original ∈ exp_names_exps es → renamed ≠ original) ∧
    lift_exps mode bound ren (n,ds,used) trees = (compiled,n1,ds1,used1) →
    ∃ final, lift_global_decs (REVERSE ds1) base final ∧
      ∀ source locals,
        lift_scope lift_runtime_rel captures bound ren (n,ds,used) source initial locals →
        lift_scope lift_runtime_rel captures bound ren (n1,ds1,used1) source final locals ∧
        ∀ (s s' : evalSem.state φ) target,
          s.clock ≤ clock ∧ lift_state_rel lift_runtime_rel D s s' ∧ target.c = final.c ∧
          (∀ id, (∀ name, id = Short name → name ∈ exp_free_names_exps compiled) →
            nsLookup target.v id = nsLookup (nsBindList locals final.v) id) →
          lift_eval_refinement lift_runtime_rel D (LIST_REL lift_runtime_rel)
            (evaluate s source (REVERSE es)) (evaluate s' target (REVERSE compiled)) := by
  intro h ts l c mode b r n ds u comp n1 ds1 u1 base ini hh
  obtain ⟨last,hlast,H⟩ := lift_exps_sim clock D es h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hh
  refine ⟨last,hlast,fun a ls hs => ⟨(H a ls hs).1,?_⟩⟩
  rintro s t g ⟨hc,hst,hgc,hgl⟩
  exact lift_evaluate_list_refinement _ D clock a g _ _
    (Aux.M8PartA.rel_rev ((H a ls hs).2 g ⟨hgc,hgl⟩)) s t ⟨hc,hst⟩

/- HOL4: (lower_exp mode bound ren st (Lift (If e1 e2 e3) fvs v [a;b;c]) = (r,st') ⇒
    ∃x y z. lift_exps mode bound ren st [a;b;c] = ([x;y;z],st') ∧ r = If x y z) ∧
  (lower_exp mode bound ren st (Lift (Log lop e1 e2) fvs v [a;b]) = (r,st') ⇒
    ∃x y. lift_exps mode bound ren st [a;b] = ([x;y],st') ∧ r = Log lop x y) ∧
  (lower_exp mode bound ren st (Lift (Let NONE e1 e2) fvs v [a;b]) = (r,st') ⇒
    ∃x y. lift_exps mode bound ren st [a;b] = ([x;y],st') ∧ r = Let NONE x y) ∧
  (lower_exp mode bound ren st (Lift (Raise e1) fvs v [a]) = (r,st') ⇒
    ∃x. lift_exps mode bound ren st [a] = ([x],st') ∧ r = Raise x) -/
theorem lower_exp_exps (lop : ast.lop) :
  (lower_exp mode bound ren st (Lift (If e1 e2 e3) fvs value [a,b,c]) = (r,st') →
    ∃ x y z, lift_exps mode bound ren st [a,b,c] = ([x,y,z],st') ∧ r = If x y z) ∧
  (lower_exp mode bound ren st (Lift (Log (lop : ast.lop) e1 e2) fvs value [a,b]) = (r,st') →
    ∃ x y, lift_exps mode bound ren st [a,b] = ([x,y],st') ∧ r = Log lop x y) ∧
  (lower_exp mode bound ren st (Lift (Let none e1 e2) fvs value [a,b]) = (r,st') →
    ∃ x y, lift_exps mode bound ren st [a,b] = ([x,y],st') ∧ r = Let none x y) ∧
  (lower_exp mode bound ren st (Lift (Raise e1) fvs value [a]) = (r,st') →
    ∃ x, lift_exps mode bound ren st [a] = ([x],st') ∧ r = Raise x) := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    intro h
    rw [lower_exp] at h
    simp only [lift_exps]
    simp only [Prod.mk.injEq] at h
    rw [← h.1,← h.2]
    first | exact ⟨_,_,_,rfl,rfl⟩ | exact ⟨_,_,rfl,rfl⟩ | exact ⟨_,rfl,rfl⟩

/- HOL4: lift_state_fresh (n,ds,used) ∧ lift_global_decs (REVERSE ds) base env ∧
  lift_pure_value env e v ∧ check_exp_constructors env.c e ∧
  emit_value e (n,ds,used) = (compiled,n1,ds1,used1) ⇒
  ∃final.
    lift_global_decs (REVERSE ds1) base final ∧
    ∀R captures bound ren source locals.
      lift_scope R captures bound ren (n,ds,used) source env locals ⇒
      lift_scope R captures bound ren (n1,ds1,used1) source final locals ∧
      ∀target.
        (∀id. (∀name. id = Short name ⇒ name ∈ exp_free_names compiled) ⇒
          nsLookup target.v id = nsLookup (nsBindList locals final.v) id) ⇒
        ∀s:'ffi evalSem$state. evaluate s target [compiled] = (s,Rval [v]) -/
theorem lift_emit_value_sim {φ : Type} (v : semanticPrimitives.v) : lift_state_fresh (n,ds,used) ∧ lift_global_decs (REVERSE ds) base env ∧
  lift_pure_value env e v ∧ check_exp_constructors env.c e ∧
  emit_value e (n,ds,used) = (compiled,n1,ds1,used1) →
  ∃ final, lift_global_decs (REVERSE ds1) base final ∧
    ∀ R captures bound ren source locals,
      lift_scope R captures bound ren (n,ds,used) source env locals →
      lift_scope R captures bound ren (n1,ds1,used1) source final locals ∧
      ∀ target, (∀ id, (∀ name, id = Short name → name ∈ exp_free_names compiled) →
        nsLookup target.v id = nsLookup (nsBindList locals final.v) id) →
        ∀ s : evalSem.state φ, evaluate s target [compiled] = (s,Rval [v]) := by
  rintro ⟨hf,hg,hv,hc,he⟩
  have hx := emit_value_extends he
  have hd := emit_value_decs_avoid _ _ _ _ ⟨hf,he⟩
  cases he
  have gl : lift_global_decs (REVERSE (Dlet NoLocs (Pvar (make_name n)) e::ds)) base
      {env with v := nsBind (make_name n) v env.v} := by
    simp only [REVERSE,List.reverse_cons]
    exact (lift_global_decs_append_iff _ _ _ _).mpr ⟨env,hg,.valDecl hv hc .nil⟩
  refine ⟨_,gl,?_⟩
  intro R captures bound ren source locals hs
  refine ⟨lift_scope_decs_avoid ⟨hs,hx,hd,hg,gl⟩,fun target ht s => ?_⟩
  have hl := ht (Short (make_name n)) (by
    intro x h
    cases h
    change exp_free_names _ _
    rw [exp_free_names]
    exact .inl rfl)
  rw [evaluate,hl,Aux.M8PartA.bind_short,hs.2.2.2.2.2.2.2 n (Nat.le_refl _)]
  simp [namespaceProps.Aux.nsLookup_nsBind_eq]

theorem _root_.Aux.M8PartA.rec_bindings (fs : Funs) (a : EnvV)
    (v0 : «namespace» modN varN v) :
    build_rec_env fs a v0 =
      nsBindList ((fs.map Prod.fst).map (fun x => (x,Recclosure a fs x))) v0 := by
  simp [build_rec_env,nsBindList,FOLDR,List.foldr_map,Function.comp_def]

theorem _root_.Aux.M8PartA.rec_lookup (xs : List varN) (a : EnvV) (fs : Funs)
    (x : varN) (h : x ∈ xs) :
    ALOOKUP (xs.map (fun y => (y,Recclosure a fs y))) x = some (Recclosure a fs x) := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    simp only [List.map_cons,ALOOKUP]
    split
    · subst_vars; rfl
    · rename_i hn
      exact ih ((List.mem_cons.mp h).resolve_left (Ne.symm hn))

theorem _root_.Aux.M8PartA.rec_updates {xs ys : List varN} {r : Ren}
    (hd : ALL_DISTINCT xs) (hl : LENGTH ys = LENGTH xs) :
    LIST_REL (fun x y => rename_var (FUPDATE_LIST r (ZIP (xs,ys))) (Short x) = (Short y : IdN)) xs ys := by
  have hh := rename_var_updates_distinct (ren := r) (bindings := ZIP (xs,ys))
    (by rw [MAP,(Aux.M8PartA.zip_both _ _ hl).1]; exact hd)
  generalize FUPDATE_LIST r (ZIP (xs,ys)) = r' at hh ⊢
  clear hd
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [LENGTH,LIST_REL]
  | cons x xs ih =>
    cases ys with
    | nil => simp [LENGTH] at hl
    | cons y ys =>
      rw [ZIP] at hh
      exact ⟨hh.1,ih (ys := ys) (by simpa using hl) hh.2⟩

set_option maxHeartbeats 3000000 in

/- HOL4: (∀f x e. MEM (f,x,e) funs ⇒ lift_exp_sim (:'ffi) clock D e) ∧
  lift_exp_sim (:'ffi) clock D body ⇒
  lift_exp_sim (:'ffi) clock D (Letrec funs body) -/
theorem lift_exp_sim_letrec {φ : Type} (clock : Nat) (D : DR) (funs : Funs) (body : exp) :
  (∀ f x e, (f,x,e) ∈ funs → lift_exp_sim (φ := φ) (itself.the_value : itself φ) clock D e) ∧
  lift_exp_sim (φ := φ) (itself.the_value : itself φ) clock D body →
  lift_exp_sim (φ := φ) (itself.the_value : itself φ) clock D (Letrec funs body) := by
  rintro ⟨hfs,hbody⟩ tree k f mode b r n ds u d m ys w base ini ⟨ha,ho,hc,hl,hf,hg,hr,he⟩
  obtain ⟨ts,k1,g1,ha1⟩ : ∃ ts k g, annotate_funs [] funs = (ts,k,g) := ⟨_,_,_,rfl⟩
  obtain ⟨a,k2,g2,ha2⟩ : ∃ a k g, annotate_exp [] body = (a,k,g) := ⟨_,_,_,rfl⟩
  have all : ∀ z, exp_names (Letrec funs body) z → bump z 0 ≤ n :=
    fun z hz => Nat.le_trans (annotate_all_name_bound.1 _ _ _ _ _ _ ⟨ha,ho,hz⟩) hl
  have ext := lift_annotated_state_properties ⟨ha,ho,hl,hf,he⟩
  rw [annotate_exp,ha1,ha2] at ha
  cases ha
  simp only [source_dce.no_Open,every_exp,source_dce.is_Open,not_false_eq_true,true_and] at ho
  rw [check_exp_constructors] at hc
  have ho1 : EVERY (fun z => source_dce.no_Open z.2.2) funs := ho.2
  have hc1 : EVERY (fun z => check_exp_constructors base.c z.2.2) funs := hc.1
  have htree := annotate_tree_names_bounded.2.2.2 _ _ _ _ _ ⟨ha1,ho1⟩
  have hlen := annotate_LENGTH.2.2 _ _ _ _ _ ha1
  obtain ⟨hk1,hk2⟩ := Nat.max_le.mp (Nat.le_trans bump_all_le hl)
  let xs := funs.map Prod.fst
  have hn : EVERY (fun x => bump x 0 ≤ n) xs :=
    (Aux.PartB_EVERY_iff _ _).mpr (fun x h => all x (by rw [exp_names]; exact .inl (recursive_names_all_names _ _ h)))
  have sub1 : SUBSET (FDOM (delete_all xs g1)) (FDOM (delete_all xs (FUNION g2 g1))) :=
    fun x h => Aux.M8PartA.dom_delete.mpr ⟨Aux.M8PartA.union_dom.mpr (.inr (Aux.M8PartA.dom_delete.mp h).1),
      (Aux.M8PartA.dom_delete.mp h).2⟩
  have sub2 : SUBSET (FDOM (delete_all xs g2)) (FDOM (delete_all xs (FUNION g2 g1))) :=
    fun x h => Aux.M8PartA.dom_delete.mpr ⟨Aux.M8PartA.union_dom.mpr (.inl (Aux.M8PartA.dom_delete.mp h).1),
      (Aux.M8PartA.dom_delete.mp h).2⟩
  have he := Aux.M8PartA.route he
  by_cases cond : mode ≠ KeepValue ∧ maps_disjoint (delete_all xs g1) b
  · obtain ⟨zs,n0,d0,u0,hch⟩ : ∃ zs n0 d0 u0, choose_names b xs (n,ds,u) = (zs,n0,d0,u0) :=
      ⟨_,_,_,_,rfl⟩
    obtain ⟨hf0,hn0,hd0eq,hzlen,hdz,hu,_,_⟩ := choose_names_fresh _ _ _ _ _ _ _ _ _ ⟨hn,hf,hch⟩
    subst d0
    let b' := delete_all xs b
    let r' := FUPDATE_LIST r (ZIP (xs,zs))
    let ps := ZIP (zs,funs.map fun z => z.2.1)
    obtain ⟨gs,n1,ds1,u1,hgs⟩ : ∃ gs n1 ds1 u1, lift_funs (bind_all xs b') r' (n0,ds,u0) ps ts =
        (gs,n1,ds1,u1) := ⟨_,_,_,_,rfl⟩
    rw [lower_exp] at he
    dsimp only at he
    rw [if_pos cond] at he
    rw [hch] at he
    dsimp only at he
    rw [hgs] at he
    change lift_exp mode b' r' (n1,Dletrec NoLocs gs :: ds1,u1) a = (d,m,ys,w) at he
    have hzp := Aux.M8PartA.zip_both zs (funs.map fun z => z.2.1) (by rw [hzlen]; simp [xs])
    have hlen' : LENGTH zs = LENGTH funs := by rw [hzlen]; simp [xs]
    have eq : gs.map Prod.fst = zs := by
      have hh := lift_funs_names_prefix hgs
      rw [hlen,← hlen'] at hh
      simpa [MAP,TAKE,LENGTH,ps,hzp.1] using hh
    have hdz' : ALL_DISTINCT (gs.map Prod.fst) := by rw [eq]; exact hdz
    have hr' := choose_names_renaming_hygiene (ren := r) (exp_names (Letrec funs body))
      ⟨hn,hf,hch,all,fun p q h hq => hr p q h q hq rfl⟩
    have hr1 : ∀ x y, FLOOKUP r' x = some y ∧ y ≠ x → ¬ exp_names_funs funs y :=
      fun x y h hy => hr' x y h (by rw [exp_names]; exact .inl hy)
    have hk10 := Nat.le_trans hk1 hn0
    obtain ⟨mid,hmid⟩ := lift_funs_global_decs clock D _ _ _ _ ps _ _ _ _ _ _ _ _ _ base ini
      ⟨hfs,ha1,hzp.2,Aux.M8PartA.every_and ho1 hc1,hk10,hf0,hg,hr1,hgs⟩
    have hstep := lift_exp_state_extends.2.2.2.2 _ _ _ _ _ _ _ hgs
    obtain ⟨hf1,hd1⟩ := lift_exp_fresh.2.2.2.2 _ _ _ _ _ _ _ ⟨hgs,htree,hk10,hf0⟩
    have hcg : EVERY (fun z => check_exp_constructors mid.c z.2.2) gs := by
      rw [lift_global_decs_constructors _ _ _ hmid]
      exact lift_exp_constructors.2.2.2.2 _ _ _ _ _ _ _ _ ⟨hgs,annotate_constructors.2.2.2 _ _ _ _ _ _ ⟨ha1,hc1⟩⟩
    have hmid' : lift_global_decs (REVERSE (Dletrec NoLocs gs :: ds1)) base
        {mid with v := build_rec_env gs mid mid.v} :=
      emit_rec_global_decs (n := n1) (used := u1) (n1 := n1) (used1 := u1) ⟨hmid,hdz',hcg,rfl⟩
    obtain ⟨last,hlast,H⟩ := hbody a k2 g2 mode b' r' n1 (Dletrec NoLocs gs :: ds1) u1 d m ys w base _
      ⟨ha2,ho.1,hc.2,Nat.le_trans (Nat.le_trans hk2 hn0) hstep.1,hf1,hmid',
        fun x y h z hz hzy => hr' x y h (by rw [exp_names]; exact .inr (hzy.symm ▸ hz)),.inr he⟩
    refine ⟨last,hlast,fun src ls sc => ⟨lift_scope_decs_avoid ⟨sc,ext.2.1,ext.2.2.1,hg,hlast⟩,?_⟩⟩
    rintro s t g ⟨hcl,hst,gc,gl⟩
    rw [evaluate]
    split
    · rename_i dist
      have hd0 : ALL_DISTINCT xs := dist
      have hrel : LIST_REL (fun x y => rename_var r' (Short x) = (Short y : IdN)) xs (gs.map Prod.fst) := by
        rw [eq]
        exact Aux.M8PartA.rec_updates hd0 hzlen
      have hw := choose_names_renaming_wf _ _ _ _ _ _ _ _ _ _ ⟨sc.1,hf,hn,hch⟩
      have sc0 : lift_scope lift_runtime_rel (delete_all xs (FUNION g2 g1)) b' r' (n0,ds,u0) src ini ls := by
        apply lift_scope_renaming_cong
        refine ⟨lift_scope_discard_reserved_bindings ⟨sc,Aux.M8PartA.disj_intro
          (fun _ h => (Aux.M8PartA.dom_delete.mp h).2),?_,?_,hn0⟩,hw,?_⟩
        · rw [hu]; exact fun _ h => .inl (.inl h)
        · rw [hu]; exact fun _ h => .inl (.inr h)
        · intro x h
          apply rename_var_updates_other
          rw [MAP,(Aux.M8PartA.zip_both _ _ hzlen).1]
          exact h.elim (fun h => (Aux.M8PartA.dom_delete.mp h).2) (fun h => (Aux.M8PartA.dom_delete.mp h).2)
      have hu0 : SUBSET (LIST_TO_SET (gs.map Prod.fst)) (FDOM u0) := by
        rw [eq,hu]; exact fun _ h => .inr h
      have fresh : ∀ y k, y ∈ gs.map Prod.fst ∧ n0 ≤ k → y ≠ make_name k := by
        rintro y k ⟨hy,hk⟩ rfl
        have h := hu0 _ hy
        change (FLOOKUP u0 (make_name k)).isSome at h
        rw [show FLOOKUP u0 (make_name k) = none from hf0 k hk] at h
        cases h
      have mem : ∀ x y, FDOM (FUNION g2 g1) x ∧ rename_var r' (Short x) = (Short y : IdN) →
          (x ∈ xs ↔ y ∈ gs.map Prod.fst) := by
        rw [eq]
        apply choose_names_capture_membership _ ⟨hn,hf,hch,sc.1,?_⟩
        intro x h
        rcases Aux.M8PartA.union_dom.mp h with h|h
        · exact Nat.le_trans (annotate_free_name_bound.1 _ _ _ _ _ _ ⟨ha2,h⟩) hk2
        · exact Nat.le_trans (annotate_free_name_bound.2.2.2 _ _ _ _ _ _ ⟨ha1,h⟩) hk1
      have sc1' := lift_scope_closed ⟨lift_scope_domain_subset ⟨sub1,sc0⟩,by
        rw [maps_disjoint_domains]
        exact Aux.M8PartA.disj_intro (fun x h h' =>
          Aux.M8PartA.disj (maps_disjoint_domains.mp cond.2) h (Aux.M8PartA.dom_delete.mp h').1)⟩
      have cert : lift_rec_certificate lift_runtime_rel src funs mid gs r' := by
        apply lift_scope_rec_certificate (locals := []) (n1 := n1) (used1 := u1)
          (base := base) (initial := ini) (ds := ds) (n := n0) (used := u0) (bound := b')
        refine ⟨ha1,Aux.M8PartA.every_and ho1 (by rw [lift_scope_constructors sc,lift_global_decs_constructors _ _ _ hg]; exact hc1),
          hd0,hdz',hrel,hk10,hf0,?_,hg,hmid,sc1',fun x y h =>
            mem _ _ ⟨Aux.M8PartA.union_dom.mpr (.inr h.1),h.2⟩,fresh,?_⟩
        · rw [eq,Aux.M8PartA.zip_eq]; exact hgs
        · intro p q h z hz hq
          exact hr1 p q h (hq.symm ▸ hz)
      have sc2 := lift_scope_decs_avoid ⟨lift_scope_domain_subset ⟨sub2,sc0⟩,hstep,hd1,hg,hmid⟩
      refine (H _ _ ?_).2 s t g ⟨hcl,hst,gc,gl⟩
      rw [Aux.M8PartA.rec_bindings,Aux.M8PartA.rec_bindings]
      apply lift_scope_renamed_global_bindings (names' := gs.map Prod.fst) (names := xs)
      refine ⟨lift_scope_emit_dec (d := Dletrec NoLocs gs) ⟨sc2,rfl⟩,
        by simp [xs,Function.comp_def],by simp [Function.comp_def],
        Aux.M8PartA.disj_intro (fun x h h' => (Aux.M8PartA.dom_delete.mp h').2 h),
        fun x h => hstep.2.1 x (hu0 x h),fun x y h =>
          mem _ _ ⟨Aux.M8PartA.union_dom.mpr (.inl h.1),h.2⟩,?_,?_,
        fun x k h => fresh x k ⟨h.1,Nat.le_trans hstep.1 h.2⟩⟩
      · rintro x y ⟨hx,hm,hrx⟩
        have hy := (mem x y ⟨Aux.M8PartA.union_dom.mpr (.inl hx),hrx⟩).mp hm
        rw [Aux.M8PartA.rec_lookup _ _ _ _ hm,Aux.M8PartA.rec_lookup _ _ _ _ hy]
        exact lift_rec_certificate_runtime_rel ⟨cert,hm,hrx⟩
      · rw [eq]
        exact lift_scope_choose_names_locals ⟨sc,hn,hf,hch⟩
    · exact .inl rfl
  · let r' := delete_all xs r
    obtain ⟨gs,n1,ds1,u1,hgs⟩ : ∃ gs n1 ds1 u1, lift_funs (bind_all xs b) r' (n,ds,u)
        (funs.map (fun z => (z.1,z.2.1))) ts = (gs,n1,ds1,u1) := ⟨_,_,_,_,rfl⟩
    obtain ⟨e,s2,hd⟩ : ∃ e s2, lift_exp mode (bind_all xs b) r' (n1,ds1,u1) a = (e,s2) := ⟨_,_,rfl⟩
    rw [lower_exp] at he
    dsimp only at he
    rw [if_neg cond] at he
    rw [hgs] at he
    dsimp only at he
    rw [hd] at he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    have hr' : ∀ x y, FLOOKUP r' x = some y ∧ y ≠ x → ∀ z, exp_names_funs funs z → y ≠ z :=
      fun x y h z hz => hr x y ⟨Aux.M8PartA.ren_lookup h.1,h.2⟩ z (by rw [exp_names]; exact .inl hz)
    obtain ⟨mid,hmid⟩ := lift_funs_global_decs clock D _ _ _ _ (funs.map fun z => (z.1,z.2.1)) _ _ _ _ _ _ _ _ _ base ini
      ⟨hfs,ha1,by simp [Function.comp_def],Aux.M8PartA.every_and ho1 hc1,hk1,hf,hg,
        fun x y h hz => hr' x y h y hz rfl,hgs⟩
    have hstep := lift_exp_state_extends.2.2.2.2 _ _ _ _ _ _ _ hgs
    obtain ⟨hf1,_⟩ := lift_exp_fresh.2.2.2.2 _ _ _ _ _ _ _ ⟨hgs,htree,hk1,hf⟩
    have hn1 := Aux.M8PartA.every_mono (Q := fun x => bump x 0 ≤ n1) (fun x hx => Nat.le_trans hx hstep.1) hn
    obtain ⟨last,hlast,H⟩ := lift_bound_exp_simulation (names := xs) (bound := b) (ren := r) clock D body hbody
      ⟨ha2,ho.1,hc.2,Nat.le_trans hk2 hstep.1,hf1,hn1,hmid,fun x y h z hz =>
        hr x y h z (by
          rw [exp_names]
          exact hz.elim Or.inr (fun hm => .inl (recursive_names_all_names _ _ hm))),hd⟩
    have eq : gs.map Prod.fst = xs := by
      have hh := lift_funs_names_prefix hgs
      rw [hlen] at hh
      simp [MAP,TAKE,LENGTH,Function.comp_def] at hh
      exact hh.trans (List.take_of_length_le (by simp))
    have hz : List.zip (gs.map Prod.fst) (funs.map (fun x => x.2.1)) = funs.map (fun x => (x.1,x.2.1)) := by
      rw [eq]
      suffices ∀ fs : Funs, List.zip (fs.map Prod.fst) (fs.map (fun x => x.2.1)) = fs.map (fun x => (x.1,x.2.1)) from this funs
      intro fs; induction fs <;> simp_all only [List.map_cons,List.map_nil,List.zip_cons_cons,List.zip_nil_left]
    have hrel : LIST_REL (fun x y => rename_var r' (Short x) = (Short y : IdN)) xs (gs.map Prod.fst) := by
      rw [eq]
      suffices ∀ l : List varN, (∀ y, y ∈ l → y ∈ xs) →
          LIST_REL (fun x y => rename_var r' (Short x) = (Short y : IdN)) l l from this xs (fun _ h => h)
      intro l
      induction l with
      | nil => intro; trivial
      | cons y l ih =>
        intro hm
        exact ⟨by simp only [r',rename_var_delete_all,if_pos (hm _ List.mem_cons_self)],
          ih (fun _ h => hm _ (List.mem_cons_of_mem _ h))⟩
    refine ⟨last,hlast,fun src ls sc => ⟨lift_scope_decs_avoid ⟨sc,ext.2.1,ext.2.2.1,hg,hlast⟩,?_⟩⟩
    rintro s t g ⟨hcl,hst,gc,gl⟩
    rw [evaluate]
    split
    · rename_i dist
      have hd0 : ALL_DISTINCT xs := dist
      have hd1 : ALL_DISTINCT (gs.map Prod.fst) := eq.symm ▸ hd0
      have sc1 := lift_scope_delete_renaming (names := xs)
        ⟨lift_scope_domain_subset ⟨sub1,sc⟩,Aux.M8PartA.disj_intro (fun _ h => (Aux.M8PartA.dom_delete.mp h).2)⟩
      have cert := lift_scope_rec_certificate (funs' := gs) (n1 := n1) (used1 := u1)
        ⟨ha1,Aux.M8PartA.every_and ho1 (by rw [lift_scope_constructors sc,lift_global_decs_constructors _ _ _ hg]; exact hc1),
        hd0,hd1,hrel,hk1,hf,by rw [hz]; exact hgs,hg,hmid,sc1,by
          rintro x y ⟨_,h⟩
          rw [eq]
          exact rename_var_delete_all_mem ⟨fun p q hp hm =>
            hr p q hp q (by rw [exp_names]; exact .inl (recursive_names_all_names _ _ hm)) rfl,h⟩,
        by
          rw [eq]
          exact fun x k h => Ne.symm (bump_make_name (Nat.le_trans ((Aux.PartB_EVERY_iff _ _).mp hn x h.1) h.2)),hr'⟩
      have avoid := (lift_annotated_state_properties ⟨ha2,ho.1,Nat.le_trans hk2 hstep.1,hf1,.inr hd⟩).2.2.1
      have cert' : lift_rec_certificate lift_runtime_rel src funs g gs r' := by
        apply lift_rec_certificate_env_cong ⟨cert,?_,?_⟩
        · exact gc.trans ((lift_global_decs_constructors _ _ _ hlast).trans
            (lift_global_decs_constructors _ _ _ hmid).symm)
        · intro i hi
          refine Eq.trans (gl i (fun y hy => by
            rw [exp_free_names]; exact ⟨.inl (hi y hy).1,(hi y hy).2⟩)) ?_
          have hz' := hz
          rw [Aux.M8PartA.zip_eq] at hz'
          rw [← hz'] at hgs
          apply lift_rec_decs_lookup ⟨ha1,ho1,hrel,hgs,avoid,hmid,hlast,?_,hi⟩
          rintro x y ⟨⟨hx,hm⟩,h⟩
          rw [← annotate_free_names.2.2.2 _ _ _ _ _ ⟨ha1,ho1⟩] at hx
          exact lift_scope_captures_protected sc1 x y ⟨Aux.M8PartA.dom_delete.mpr ⟨hx,hm⟩,h⟩
      have sc2 := lift_scope_decs_avoid ⟨lift_scope_domain_subset ⟨sub2,sc⟩,hstep,
        (lift_exp_fresh.2.2.2.2 _ _ _ _ _ _ _ ⟨hgs,htree,hk1,hf⟩).2,hg,hmid⟩
      let bs := xs.map (fun y => (y,Recclosure src funs y))
      let cs := xs.map (fun y => (y,Recclosure g gs y))
      have rel : LIST_REL (fun x y => x.1 = y.1 ∧ lift_runtime_rel x.2 y.2) bs cs := by
        suffices ∀ zs : List varN, (∀ y, y ∈ zs → y ∈ xs) →
            LIST_REL (fun x y => x.1 = y.1 ∧ lift_runtime_rel x.2 y.2)
              (zs.map (fun y => (y,Recclosure src funs y))) (zs.map (fun y => (y,Recclosure g gs y))) from
          this xs (fun y h => h)
        intro zs
        induction zs with
        | nil => intro; trivial
        | cons y zs ih =>
          intro hm
          have hy := hm y List.mem_cons_self
          exact ⟨⟨rfl,lift_rec_certificate_runtime_rel ⟨cert',hy,by rw [rename_var_delete_all,if_pos hy]⟩⟩,
            ih (fun _ h => hm _ (List.mem_cons_of_mem _ h))⟩
      have G := ((H _ _ sc2).2 bs cs ⟨by simp [bs,Function.comp_def],rel⟩).2
      rw [evaluate,if_pos hd1,Aux.M8PartA.rec_bindings,Aux.M8PartA.rec_bindings,eq]
      refine G s t _ ⟨hcl,hst,gc,fun i hi => ?_⟩
      have hcs : MAP Prod.fst cs = gs.map Prod.fst := by simp [MAP,cs,eq,Function.comp_def]
      have hh := lift_bound_lookup (globals := g.v) (globals' := nsBindList ls last.v)
        (fvs := exp_free_names e) ⟨hcs,fun i h => gl i (fun y hy => by
          rw [exp_free_names]; exact ⟨.inr (h y hy).1,(h y hy).2⟩)⟩ i hi
      simpa only [nsBindList,FOLDR,List.foldr_append] using hh
    · exact .inl rfl

/- HOL4: lift_exp_sim (:'ffi) clock D e ⇒ lift_exp_sim (:'ffi) clock D (Raise e) -/
theorem lift_exp_sim_raise {φ : Type} (clock : Nat) (D : DR) (e : exp) :
  lift_exp_sim (φ := φ) (itself.the_value : itself φ) clock D e → lift_exp_sim (φ := φ) (itself.the_value : itself φ) clock D (Raise e) := by
  intro h
  rintro tree k f mode b r n ds u d m ys w base ini ⟨ha,ho,hc,hl,hf,hg,hr,he⟩
  obtain ⟨a,k',g,hh⟩ : ∃ a k g, annotate_exp [] e = (a,k,g) := ⟨_,_,_,rfl⟩
  rw [annotate_exp,hh] at ha
  cases ha
  have he := Aux.M8PartA.route he
  simp only [source_dce.no_Open,every_exp,source_dce.is_Open,not_false_eq_true,true_and] at ho
  rw [check_exp_constructors] at hc
  obtain ⟨x,s2,hx⟩ : ∃ x s2, lift_exp mode b r (n,ds,u) a = (x,s2) := ⟨_,_,rfl⟩
  simp only [lower_exp,hx,Prod.mk.injEq] at he
  obtain ⟨rfl,rfl⟩ := he
  obtain ⟨last,hlast,H⟩ := h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ⟨hh,ho,hc,hl,hf,hg,fun x y hx z hz => hr x y hx z (by rw [exp_names]; exact hz),.inr hx⟩
  refine ⟨last,hlast,fun a ls hs => ⟨(H a ls hs).1,?_⟩⟩
  rintro s t g ⟨hcl,hst,gc,gl⟩
  exact lift_evaluate_raise_refinement ((H a ls hs).2 s t g ⟨hcl,hst,gc,
    fun i hi => gl i (fun x hx => by rw [exp_free_names]; exact hi x hx)⟩)

/- HOL4: lift_exp_sim (:'ffi) clock D e ⇒ lift_exp_sim (:'ffi) clock D (Assert e sa) -/
theorem lift_exp_sim_assert {φ : Type} (clock : Nat) (D : DR) (e : exp) (sa : shape_assert) :
  lift_exp_sim (φ := φ) (itself.the_value : itself φ) clock D e → lift_exp_sim (φ := φ) (itself.the_value : itself φ) clock D (Assert e sa) := by
  intro h
  rintro tree k f mode b r n ds u d m ys w base ini ⟨ha,ho,hc,hl,hf,hg,hr,he⟩
  obtain ⟨a,k',g,hh⟩ : ∃ a k g, annotate_exp [] e = (a,k,g) := ⟨_,_,_,rfl⟩
  rw [annotate_exp,hh] at ha
  cases ha
  have he := Aux.M8PartA.route he
  simp only [source_dce.no_Open,every_exp,source_dce.is_Open,not_false_eq_true,true_and] at ho
  rw [check_exp_constructors] at hc
  rw [lower_exp] at he
  obtain ⟨last,hlast,H⟩ := h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ⟨hh,ho,hc,hl,hf,hg,fun x y hx z hz => hr x y hx z (by rw [exp_names]; exact hz),.inr he⟩
  exact ⟨last,hlast,fun a ls hs => ⟨(H a ls hs).1,fun s t g hh =>
    lift_evaluate_assert_refinement ((H a ls hs).2 s t g hh)⟩⟩

/- HOL4: (∀p x. MEM (p,x) pes ⇒ lift_exp_sim (:'ffi) clock D x) ∧
  lift_exp_sim (:'ffi) clock D e ⇒
  lift_exp_sim (:'ffi) clock D (Handle e pes) ∧ lift_exp_sim (:'ffi) clock D (Mat e pes) -/
theorem lift_exp_sim_handle_mat {φ : Type} (clock : Nat) (D : DR) (e : exp) (pes : Rows) :
  (∀ p x, (p, x) ∈ pes → lift_exp_sim (φ := φ) (itself.the_value : itself φ) clock D x) ∧
  lift_exp_sim (φ := φ) (itself.the_value : itself φ) clock D e →
  lift_exp_sim (φ := φ) (itself.the_value : itself φ) clock D (Handle e pes) ∧
  lift_exp_sim (φ := φ) (itself.the_value : itself φ) clock D (Mat e pes) := by
  rintro ⟨hp,h⟩
  constructor
  · rintro tree k f mode b r n ds u d m ys w base ini ⟨ha,ho,hc,hl,hf,hg,hr,he⟩
    obtain ⟨a,k1,g1,h1⟩ : ∃ a k g, annotate_exp [] e = (a,k,g) := ⟨_,_,_,rfl⟩
    obtain ⟨cs,k2,g2,h2⟩ : ∃ a k g, annotate_pes [] pes = (a,k,g) := ⟨_,_,_,rfl⟩
    rw [annotate_exp,h1,h2] at ha
    cases ha
    have he := Aux.M8PartA.route he
    simp only [source_dce.no_Open,every_exp,source_dce.is_Open,not_false_eq_true,true_and] at ho
    rw [check_exp_constructors] at hc
    obtain ⟨x,n2,ds2,u2,hx⟩ : ∃ x n2 ds2 u2, lift_exp mode b r (n,ds,u) a = (x,n2,ds2,u2) := ⟨_,_,_,_,rfl⟩
    obtain ⟨rs,s2,hy⟩ : ∃ rs s2, lift_pes mode b r (n2,ds2,u2) (pes.map Prod.fst) cs = (rs,s2) := ⟨_,_,rfl⟩
    simp only [lower_exp,hx,hy,Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    obtain ⟨last,hlast,H⟩ := lift_exp_pes_sim clock D e pes ⟨h,hp,h1,h2,ho.1,hc.1,Aux.M8PartA.every_and ho.2 hc.2,
      Nat.le_trans (Nat.le_max_left _ _) hl,Nat.le_trans (Nat.le_max_right _ _) hl,hf,hg,
      fun x y hx => ⟨fun h => hr x y hx y (by rw [exp_names]; exact .inl h) rfl,
        fun h => hr x y hx y (by rw [exp_names]; exact .inr h) rfl⟩,hx,hy⟩
    refine ⟨last,hlast,fun a ls hs => ⟨(H a ls hs).1,?_⟩⟩
    rintro s t g ⟨hcl,hst,gc,gl⟩
    obtain ⟨E,P⟩ := (H a ls hs).2 g ⟨gc,fun i hi => gl i (fun x hx => by rw [exp_free_names]; exact hi x hx)⟩
    have ec : a.c = g.c := (H a ls hs).1.2.1.1.trans gc.symm
    have hh := lift_evaluate_handle_refinement (lift_closure_certificate lift_runtime_rel) (lift_runtime_env lift_runtime_rel)
      D s t a g e x pes rs
    rw [lift_runtime_rel_value_rel] at hh
    refine hh ⟨ec,(lift_annotated_pes_patterns ⟨h2,hy⟩).symm,E s t ⟨hcl,hst⟩,?_⟩
    rintro t1 t2 v1 v2 ⟨k1,k2,k3⟩
    exact lift_runtime_evaluate_match_refinement t1 t2 ⟨P,Nat.le_trans k1 hcl,ec,k2,k3,k3⟩
  · rintro tree k f mode b r n ds u d m ys w base ini ⟨ha,ho,hc,hl,hf,hg,hr,he⟩
    obtain ⟨a,k1,g1,h1⟩ : ∃ a k g, annotate_exp [] e = (a,k,g) := ⟨_,_,_,rfl⟩
    obtain ⟨cs,k2,g2,h2⟩ : ∃ a k g, annotate_pes [] pes = (a,k,g) := ⟨_,_,_,rfl⟩
    rw [annotate_exp,h1,h2] at ha
    cases ha
    have he := Aux.M8PartA.route he
    simp only [source_dce.no_Open,every_exp,source_dce.is_Open,not_false_eq_true,true_and] at ho
    rw [check_exp_constructors] at hc
    obtain ⟨x,n2,ds2,u2,hx⟩ : ∃ x n2 ds2 u2, lift_exp mode b r (n,ds,u) a = (x,n2,ds2,u2) := ⟨_,_,_,_,rfl⟩
    obtain ⟨rs,s2,hy⟩ : ∃ rs s2, lift_pes mode b r (n2,ds2,u2) (pes.map Prod.fst) cs = (rs,s2) := ⟨_,_,rfl⟩
    simp only [lower_exp,hx,hy,Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    obtain ⟨last,hlast,H⟩ := lift_exp_pes_sim clock D e pes ⟨h,hp,h1,h2,ho.1,hc.1,Aux.M8PartA.every_and ho.2 hc.2,
      Nat.le_trans (Nat.le_max_left _ _) hl,Nat.le_trans (Nat.le_max_right _ _) hl,hf,hg,
      fun x y hx => ⟨fun h => hr x y hx y (by rw [exp_names]; exact .inl h) rfl,
        fun h => hr x y hx y (by rw [exp_names]; exact .inr h) rfl⟩,hx,hy⟩
    refine ⟨last,hlast,fun a ls hs => ⟨(H a ls hs).1,?_⟩⟩
    rintro s t g ⟨hcl,hst,gc,gl⟩
    obtain ⟨E,P⟩ := (H a ls hs).2 g ⟨gc,fun i hi => gl i (fun x hx => by rw [exp_free_names]; exact hi x hx)⟩
    have ec : a.c = g.c := (H a ls hs).1.2.1.1.trans gc.symm
    have hh := lift_evaluate_mat_refinement (lift_closure_certificate lift_runtime_rel) (lift_runtime_env lift_runtime_rel)
      D s t a g e x pes rs
    rw [lift_runtime_rel_value_rel] at hh
    refine hh ⟨ec,(lift_annotated_pes_patterns ⟨h2,hy⟩).symm,E s t ⟨hcl,hst⟩,?_⟩
    rintro t1 t2 v1 v2 ⟨k1,k2,k3⟩
    exact lift_runtime_evaluate_match_refinement t1 t2 ⟨P,Nat.le_trans k1 hcl,ec,k2,k3,lift_runtime_rel_refl⟩

/- HOL4: lift_exp_sim (:'ffi) clock D (Lit lit) -/
theorem lift_exp_sim_lit {φ : Type} (clock : Nat) (D : DR) (lit : ast.lit) :
  lift_exp_sim (φ := φ) (itself.the_value : itself φ) clock D (Lit lit) := by
  rintro tree k f mode b r n ds u d m ys w base ini ⟨ha,ho,hc,hl,hf,hg,hr,he⟩
  rcases lift_annotated_literal lit ⟨ha,he⟩ with ⟨rfl,hs⟩|hv
  · cases hs
    refine ⟨ini,hg,fun a ls hs => ⟨hs,fun s t g hh => ?_⟩⟩
    rw [evaluate,evaluate]
    exact .inr ⟨hh.2.1,lift_runtime_rel_refl,trivial⟩
  · obtain ⟨last,hlast,H⟩ := lift_emit_value_sim (φ := φ) (Litv lit)
      ⟨hf,hg,fun _ hl _ _ _ _ _ => hl _,by rw [check_exp_constructors]; trivial,hv⟩
    refine ⟨last,hlast,fun a ls hs => ⟨(H _ _ _ _ _ _ hs).1,fun s t g hh => ?_⟩⟩
    rw [evaluate,(H _ _ _ _ _ _ hs).2 g hh.2.2.2 t]
    exact .inr ⟨hh.2.1,lift_runtime_rel_refl,trivial⟩

/- HOL4: lift_exp_sim (:'ffi) clock D (Var id) -/
theorem lift_exp_sim_var {φ : Type} (clock : Nat) (D : DR) (i : IdN) :
  lift_exp_sim (φ := φ) (itself.the_value : itself φ) clock D (Var i) := by
  rintro tree k f mode b r n ds u d m ys w base ini ⟨ha,ho,hc,hl,hf,hg,hr,he⟩
  have hv := lift_annotated_variable (mode := mode) (bound := b) (ren := r) (st := (n,ds,u)) i ha
  have he' : (Ident (rename_var r i),(n,ds,u)) = (d,m,ys,w) := he.elim (hv.1.symm.trans ·) (hv.2.symm.trans ·)
  cases he'
  refine ⟨ini,hg,fun a ls hs => ⟨hs,fun s t g hh => ?_⟩⟩
  have hl := hh.2.2.2 (rename_var r i) (by
    intro x hx
    rw [hx,exp_free_names]
    exact .inl rfl)
  have hrel : OPTREL lift_runtime_rel (nsLookup a.v i) (nsLookup g.v (rename_var r i)) := by
    rw [hl]
    cases i with
    | Long m x => exact hs.2.1.2.1 m x
    | Short x =>
      refine hs.2.1.2.2 x ?_
      simp only [annotate_exp,Prod.mk.injEq] at ha
      rw [← ha.2.2]
      simp [FDOM,FUPDATE]
  rw [evaluate,evaluate]
  cases h1 : nsLookup a.v i <;> cases h2 : nsLookup g.v (rename_var r i) <;> rw [h1,h2] at hrel
  · exact .inl rfl
  · cases hrel
  · cases hrel
  · exact .inr ⟨hh.2.1,hrel,trivial⟩

/- HOL4: lift_app_sim (:'ffi) clock D ∧ (∀e. MEM e es ⇒ lift_exp_sim (:'ffi) clock D e) ⇒
  lift_exp_sim (:'ffi) clock D (App op es) -/
theorem lift_exp_sim_app {φ : Type} (clock : Nat) (D : DR) (op : ast.op) (es : List exp) :
  lift_app_sim (φ := φ) (itself.the_value : itself φ) clock D ∧
  (∀ e, e ∈ es → lift_exp_sim (φ := φ) (itself.the_value : itself φ) clock D e) →
  lift_exp_sim (φ := φ) (itself.the_value : itself φ) clock D (App op es) := by
  rintro ⟨happ,hsim⟩ tree k f mode b r n ds u d m ys w base ini ⟨ha,ho,hc,hl,hf,hg,hr,he⟩
  obtain ⟨xs,k',g,hh⟩ : ∃ a k g, annotate_exps [] es = (a,k,g) := ⟨_,_,_,rfl⟩
  rw [annotate_exp,hh] at ha
  cases ha
  have he := Aux.M8PartA.route he
  simp only [source_dce.no_Open,every_exp,source_dce.is_Open,not_false_eq_true,true_and] at ho
  rw [check_exp_constructors] at hc
  obtain ⟨zs,s2,hx⟩ : ∃ x s2, lift_exps (if allow_lift op es then mode else KeepValue) b r (n,ds,u) xs = (x,s2) := ⟨_,_,rfl⟩
  simp only [lower_exp,hx,Prod.mk.injEq] at he
  obtain ⟨rfl,rfl⟩ := he
  obtain ⟨last,hlast,H⟩ := lift_exps_simulation clock D es hsim _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ⟨hh,ho,hc,hl,hf,hg,fun x y hx z hz => hr x y hx z (by rw [exp_names]; exact hz),hx⟩
  refine ⟨last,hlast,fun a ls hs => ⟨(H a ls hs).1,?_⟩⟩
  rintro s t g ⟨hcl,hst,gc,gl⟩
  exact happ op es _ s t a g ⟨hcl,hst,(H a ls hs).2 s t g ⟨hcl,hst,gc,
    fun i hi => gl i (fun x hx => by rw [exp_free_names]; exact hi x hx)⟩⟩

/- HOL4: lift_exp_sim (:'ffi) clock D e1 ∧ lift_exp_sim (:'ffi) clock D e2 ⇒
  lift_exp_sim (:'ffi) clock D (Log lop e1 e2) -/
theorem lift_exp_sim_log {φ : Type} (clock : Nat) (D : DR) (lop : ast.lop) (e1 e2 : exp) :
  lift_exp_sim (φ := φ) (itself.the_value : itself φ) clock D e1 ∧ lift_exp_sim (φ := φ) (itself.the_value : itself φ) clock D e2 →
  lift_exp_sim (φ := φ) (itself.the_value : itself φ) clock D (Log lop e1 e2) := by
  rintro ⟨h1,h2⟩ tree k f mode b r n ds u d m ys w base ini ⟨ha,ho,hc,hl,hf,hg,hr,he⟩
  obtain ⟨a1,k1,g1,ha1⟩ : ∃ a k g, annotate_exp [] e1 = (a,k,g) := ⟨_,_,_,rfl⟩
  obtain ⟨a2,k2,g2,ha2⟩ : ∃ a k g, annotate_exp [] e2 = (a,k,g) := ⟨_,_,_,rfl⟩
  rw [annotate_exp,ha1,ha2] at ha
  cases ha
  have hx := Aux.M8PartA.exps_cons ha1 (Aux.M8PartA.exps_one ha2)
  simp only [source_dce.no_Open,every_exp,source_dce.is_Open,not_false_eq_true,true_and] at ho
  rw [check_exp_constructors] at hc
  obtain ⟨x,y,hy,rfl⟩ := (lower_exp_exps (e3 := e1) (c := a1) lop).2.1 (Aux.M8PartA.route he)
  obtain ⟨last,hlast,H⟩ := lift_exps_sim clock D [e1,e2] (by
      intro e hm
      rcases List.mem_cons.mp hm with rfl|hm
      · exact h1
      · cases List.mem_singleton.mp hm
        exact h2) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ⟨hx,⟨ho.1,ho.2,trivial⟩,⟨hc.1,hc.2,trivial⟩,hl,hf,hg,fun x y hx z hz => hr x y hx z (by
      change exp_names_exps _ _ at hz
      simp only [exp_names_exps] at hz
      rw [exp_names]
      rcases hz with hz|hz|hz
      · exact .inl hz
      · exact .inr hz
      · cases hz),hy⟩
  refine ⟨last,hlast,fun a ls hs => ⟨(H a ls hs).1,?_⟩⟩
  rintro s t g ⟨hcl,hst,gc,gl⟩
  obtain ⟨E1,E2,_⟩ := (H a ls hs).2 g ⟨gc,fun i hi => gl i (fun x hx => by
    have hz := hi x hx
    change exp_free_names_exps _ _ at hz
    simp only [exp_free_names_exps] at hz
    rw [exp_free_names]
    rcases hz with hz|hz|hz
    · exact .inl hz
    · exact .inr hz
    · cases hz)⟩
  have hh := lift_evaluate_log_refinement (lift_closure_certificate lift_runtime_rel) (lift_runtime_env lift_runtime_rel)
    D s t a g lop e1 x e2 y
  rw [lift_runtime_rel_value_rel] at hh
  exact hh ⟨E1 s t ⟨hcl,hst⟩,fun t1 t2 k => E2 t1 t2 ⟨Nat.le_trans k.1 hcl,k.2⟩⟩

/- HOL4: lift_exp_sim (:'ffi) clock D e1 ∧ lift_exp_sim (:'ffi) clock D e2 ∧
  lift_exp_sim (:'ffi) clock D e3 ⇒
  lift_exp_sim (:'ffi) clock D (If e1 e2 e3) -/
theorem lift_exp_sim_if {φ : Type} (clock : Nat) (D : DR) (e1 e2 e3 : exp) :
  lift_exp_sim (φ := φ) (itself.the_value : itself φ) clock D e1 ∧ lift_exp_sim (φ := φ) (itself.the_value : itself φ) clock D e2 ∧ lift_exp_sim (φ := φ) (itself.the_value : itself φ) clock D e3 →
  lift_exp_sim (φ := φ) (itself.the_value : itself φ) clock D (If e1 e2 e3) := by
  rintro ⟨h1,h2,h3⟩ tree k f mode b r n ds u d m ys w base ini ⟨ha,ho,hc,hl,hf,hg,hr,he⟩
  obtain ⟨a1,k1,g1,ha1⟩ : ∃ a k g, annotate_exp [] e1 = (a,k,g) := ⟨_,_,_,rfl⟩
  obtain ⟨a2,k2,g2,ha2⟩ : ∃ a k g, annotate_exp [] e2 = (a,k,g) := ⟨_,_,_,rfl⟩
  obtain ⟨a3,k3,g3,ha3⟩ : ∃ a k g, annotate_exp [] e3 = (a,k,g) := ⟨_,_,_,rfl⟩
  rw [annotate_exp,ha1,ha2,ha3] at ha
  cases ha
  have hx := Aux.M8PartA.exps_cons ha1 (Aux.M8PartA.exps_cons ha2 (Aux.M8PartA.exps_one ha3))
  simp only [source_dce.no_Open,every_exp,source_dce.is_Open,not_false_eq_true,true_and] at ho
  rw [check_exp_constructors] at hc
  obtain ⟨x,y,z,hy,rfl⟩ := (lower_exp_exps Andalso).1 (Aux.M8PartA.route he)
  obtain ⟨last,hlast,H⟩ := lift_exps_sim clock D [e1,e2,e3] (by
      intro e hm
      rcases List.mem_cons.mp hm with rfl|hm
      · exact h1
      rcases List.mem_cons.mp hm with rfl|hm
      · exact h2
      · cases List.mem_singleton.mp hm
        exact h3) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ⟨hx,⟨ho.1,ho.2.1,ho.2.2,trivial⟩,⟨hc.1,hc.2.1,hc.2.2,trivial⟩,hl,hf,hg,fun x y hx z hz => hr x y hx z (by
      change exp_names_exps _ _ at hz
      simp only [exp_names_exps] at hz
      rw [exp_names]
      rcases hz with hz|hz|hz|hz
      · exact .inl (.inl hz)
      · exact .inl (.inr hz)
      · exact .inr hz
      · cases hz),hy⟩
  refine ⟨last,hlast,fun a ls hs => ⟨(H a ls hs).1,?_⟩⟩
  rintro s t g ⟨hcl,hst,gc,gl⟩
  obtain ⟨E1,E2,E3,_⟩ := (H a ls hs).2 g ⟨gc,fun i hi => gl i (fun x hx => by
    have hz := hi x hx
    change exp_free_names_exps _ _ at hz
    simp only [exp_free_names_exps] at hz
    rw [exp_free_names]
    rcases hz with hz|hz|hz|hz
    · exact .inl (.inl hz)
    · exact .inl (.inr hz)
    · exact .inr hz
    · cases hz)⟩
  have hh := lift_evaluate_if_refinement (lift_closure_certificate lift_runtime_rel) (lift_runtime_env lift_runtime_rel)
    D s t a g e1 x e2 y e3 z
  rw [lift_runtime_rel_value_rel] at hh
  exact hh ⟨E1 s t ⟨hcl,hst⟩,fun t1 t2 k => E2 t1 t2 ⟨Nat.le_trans k.1 hcl,k.2⟩,
    fun t1 t2 k => E3 t1 t2 ⟨Nat.le_trans k.1 hcl,k.2⟩⟩

/- HOL4: (∀e. MEM e es ⇒ lift_exp_sim (:'ffi) clock D e) ⇒
  lift_exp_sim (:'ffi) clock D (Con cn es) -/
theorem lift_exp_sim_con {φ : Type} (clock : Nat) (D : DR) (cn : Option («namespace».id modN conN)) (es : List exp) :
  (∀ e, e ∈ es → lift_exp_sim (φ := φ) (itself.the_value : itself φ) clock D e) →
  lift_exp_sim (φ := φ) (itself.the_value : itself φ) clock D (Con cn es) := by
  rintro hsim tree k f mode b r n ds u d m ys w base ini ⟨ha,ho,hc,hl,hf,hg,hr,he⟩
  obtain ⟨xs,k',g',hh⟩ : ∃ a k g, annotate_exps [] es = (a,k,g) := ⟨_,_,_,rfl⟩
  obtain ⟨cm,args,⟨n2,ds2,u2⟩,hx,hcase⟩ := lift_annotated_constructor ⟨ha,hh,he⟩
  rw [annotate_exp,hh] at ha
  cases ha
  simp only [source_dce.no_Open,every_exp,source_dce.is_Open,not_false_eq_true,true_and] at ho
  have hc' := hc
  rw [check_exp_constructors] at hc'
  obtain ⟨last,hlast,H⟩ := lift_exps_simulation clock D es hsim _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ⟨hh,ho,hc'.2,hl,hf,hg,fun x y hx z hz => hr x y hx z (by rw [exp_names]; exact hz),hx⟩
  have hlen : LENGTH es = LENGTH args :=
    ((lift_output_lengths.1 _ _ _ _ _ _ _ hx).trans (annotate_LENGTH.1 _ _ _ _ _ hh)).symm
  have con : ∀ (s t : evalSem.state φ) a g, a.c = g.c → lift_state_rel lift_runtime_rel D s t →
      lift_eval_refinement lift_runtime_rel D (LIST_REL lift_runtime_rel)
        (evaluate s a (REVERSE es)) (evaluate t g (REVERSE args)) →
      lift_eval_refinement lift_runtime_rel D (LIST_REL lift_runtime_rel)
        (evaluate s a [Con cn es]) (evaluate t g [Con cn args]) := by
    intro s t a g h1 h2 h3
    have hr := lift_evaluate_con_refinement (lift_closure_certificate lift_runtime_rel) (lift_runtime_env lift_runtime_rel)
      D s t a g es args cn
    rw [lift_runtime_rel_value_rel] at hr
    exact hr ⟨h1,hlen,h2,h3⟩
  rcases hcase with ⟨_,rfl,hs2⟩|⟨rfl,hv,hd,hem⟩
  · cases hs2
    refine ⟨last,hlast,fun a ls hs => ⟨(H a ls hs).1,?_⟩⟩
    rintro s t g ⟨hcl,hst,gc,gl⟩
    exact con s t a g ((H a ls hs).1.2.1.1.trans gc.symm) hst ((H a ls hs).2 s t g ⟨hcl,hst,gc,
      fun i hi => gl i (fun x hx => by rw [exp_free_names]; exact hi x hx)⟩)
  · obtain ⟨val,hp,hck⟩ := lift_emitted_con_pure (cn := cn)
      ⟨hh,hv,by rw [lift_global_decs_constructors _ _ _ hlast]; exact hc,hx,hlast⟩
    have ff := ((lift_exp_fresh (limit := k)).2.2.1 _ _ _ _ _ _ _
      ⟨hx,annotate_tree_names_bounded.2.1 _ _ _ _ _ ⟨hh,ho⟩,hl,hf⟩).1
    obtain ⟨fin,hfin,G⟩ := lift_emit_value_sim (φ := φ) val ⟨ff,hlast,hp,hck,hem⟩
    refine ⟨fin,hfin,fun a ls hs => ?_⟩
    obtain ⟨S1,S2⟩ := G _ _ _ _ _ _ (H a ls hs).1
    refine ⟨S1,?_⟩
    rintro s t g ⟨hcl,hst,gc,gl⟩
    have hs0 := lift_scope_closed ⟨hs,hd⟩
    have hr := con s t a last (H a [] hs0).1.2.1.1 hst ((H a [] hs0).2 s t last ⟨hcl,hst,rfl,fun _ _ => rfl⟩)
    rw [lift_pure_value_evaluates _ _ _ hp t] at hr
    rw [S2 g gl t]
    exact hr

/- HOL4: lift_exp_sim (:'ffi) clock D body ⇒ lift_exp_sim (:'ffi) clock D (Fun arg body) -/
theorem lift_exp_sim_fun {φ : Type} (clock : Nat) (D : DR) (arg : varN) (body : exp) :
  lift_exp_sim (φ := φ) (itself.the_value : itself φ) clock D body →
  lift_exp_sim (φ := φ) (itself.the_value : itself φ) clock D (Fun arg body) := by
  rintro h tree k f mode b r n ds u d m ys w base ini ⟨ha,ho,hc,hl,hf,hg,hr,he⟩
  obtain ⟨a0,k',g',hh⟩ : ∃ a k g, annotate_exp [] body = (a,k,g) := ⟨_,_,_,rfl⟩
  obtain ⟨d',⟨n2,ds2,u2⟩,hb,hcase⟩ := lift_annotated_function ⟨ha,hh,he⟩
  rw [annotate_exp,hh] at ha
  cases ha
  simp only [source_dce.no_Open,every_exp,source_dce.is_Open,not_false_eq_true,true_and] at ho
  rw [check_exp_constructors] at hc
  obtain ⟨hk,hb0⟩ := bump_le_imp hl
  have hr' : ∀ x y, FLOOKUP r x = some y ∧ y ≠ x → ∀ z, exp_names body z ∨ z = arg → y ≠ z :=
    fun x y hx z hz => hr x y hx z (by rw [exp_names]; exact hz.symm)
  obtain ⟨last,hlast,_⟩ := h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨hh,ho,hc,hk,hf,hg,
    fun x y hx z hz => hr' x y ⟨Aux.M8PartA.ren_lookup (names := [arg]) hx.1,hx.2⟩ z (.inl hz),
    lift_function_body_routes hb⟩
  have hx := lift_function_body_state_extends hb
  have hd := lift_function_body_fresh ⟨hb,annotate_tree_names_bounded.1 _ _ _ _ _ ⟨hh,ho⟩,hk,hf⟩
  have cert : ∀ a ls, lift_scope lift_runtime_rel (fdomsub g' arg) b r (n,ds,u) a ini ls →
      lift_function_certificate lift_runtime_rel a arg body {last with v := nsBindList ls last.v} d' := by
    intro a ls hs
    exact lift_scope_function_certificate ⟨hh,ho,
      by rw [(show a.c = ini.c from hs.2.1.1).trans (lift_global_decs_constructors _ _ _ hg)]; exact hc,
      hb0,hk,hf,hb,hg,hlast,hs,hr'⟩
  rcases hcase with ⟨rfl,hs2⟩|⟨hdis,hem⟩
  · cases hs2
    refine ⟨last,hlast,fun a ls hs => ⟨lift_scope_decs_avoid ⟨hs,hx,hd.2,hg,hlast⟩,?_⟩⟩
    rintro s t g ⟨hcl,hst,gc,gl⟩
    rw [evaluate,evaluate]
    exact .inr ⟨hst,lift_runtime_rel_function_closure (lift_function_certificate_env_cong ⟨cert a ls hs,gc,
      fun i hi => gl i (fun x hx => by rw [exp_free_names]; exact hi x hx)⟩),trivial⟩
  · obtain ⟨fin,hfin,G⟩ := lift_emit_value_sim (φ := φ) (Closure last arg d') ⟨hd.1,hlast,
      fun _ _ hf _ _ _ _ => hf _ _,by
        rw [check_exp_constructors]
        exact lift_function_body_constructors ⟨hb,annotate_constructors.1 _ _ _ _ _ _
          ⟨hh,by rw [lift_global_decs_constructors _ _ _ hlast]; exact hc⟩⟩,hem⟩
    refine ⟨fin,hfin,fun a ls hs => ?_⟩
    obtain ⟨S1,S2⟩ := G _ _ _ _ _ _ (lift_scope_decs_avoid ⟨hs,hx,hd.2,hg,hlast⟩)
    refine ⟨S1,?_⟩
    rintro s t g ⟨hcl,hst,gc,gl⟩
    rw [evaluate,S2 g gl t]
    exact .inr ⟨hst,lift_runtime_rel_function_closure (cert a [] (lift_scope_closed ⟨hs,hdis⟩)),trivial⟩

/- HOL4: lift_exp_sim (:'ffi) clock D rhs ∧ lift_exp_sim (:'ffi) clock D body ⇒
  lift_exp_sim (:'ffi) clock D (Let name_option rhs body) -/
theorem lift_exp_sim_let {φ : Type} (clock : Nat) (D : DR) (name : Option varN) (rhs body : exp) :
  lift_exp_sim (φ := φ) (itself.the_value : itself φ) clock D rhs ∧ lift_exp_sim (φ := φ) (itself.the_value : itself φ) clock D body →
  lift_exp_sim (φ := φ) (itself.the_value : itself φ) clock D (Let name rhs body) := by
  rintro ⟨h1,h2⟩ tree k f mode b r n ds u d m ys w base ini ⟨ha,ho,hc,hl,hf,hg,hr,he⟩
  obtain ⟨a,k1,g1,ha1⟩ : ∃ a k g, annotate_exp [] rhs = (a,k,g) := ⟨_,_,_,rfl⟩
  obtain ⟨c,k2,g2,ha2⟩ : ∃ a k g, annotate_exp [] body = (a,k,g) := ⟨_,_,_,rfl⟩
  rw [annotate_exp,ha1,ha2] at ha
  simp only [source_dce.no_Open,every_exp,source_dce.is_Open,not_false_eq_true,true_and] at ho
  rw [check_exp_constructors] at hc
  cases name with
  | none =>
    cases ha
    have hx := Aux.M8PartA.exps_cons ha1 (Aux.M8PartA.exps_one ha2)
    obtain ⟨x,y,hy,rfl⟩ := (lower_exp_exps (e3 := rhs) (c := a) Andalso).2.2.1 (Aux.M8PartA.route he)
    obtain ⟨last,hlast,H⟩ := lift_exps_sim clock D [rhs,body] (by
        intro e hm
        rcases List.mem_cons.mp hm with rfl|hm
        · exact h1
        · cases List.mem_singleton.mp hm
          exact h2) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      ⟨hx,⟨ho.1,ho.2,trivial⟩,⟨hc.1,hc.2,trivial⟩,hl,hf,hg,fun x y hx z hz => hr x y hx z (by
        change exp_names_exps _ _ at hz
        simp only [exp_names_exps] at hz
        rw [exp_names]
        rcases hz with hz|hz|hz
        · exact .inl hz
        · exact .inr hz
        · cases hz),hy⟩
    refine ⟨last,hlast,fun a ls hs => ⟨(H a ls hs).1,?_⟩⟩
    rintro s t g ⟨hcl,hst,gc,gl⟩
    obtain ⟨E1,E2,_⟩ := (H a ls hs).2 g ⟨gc,fun i hi => gl i (fun x hx => by
      have hz := hi x hx
      change exp_free_names_exps _ _ at hz
      simp only [exp_free_names_exps] at hz
      rw [exp_free_names]
      rcases hz with hz|hz|hz
      · exact .inl hz
      · exact .inr hz
      · cases hz)⟩
    exact lift_evaluate_let_refinement _ D s t a g none none rhs x body y ⟨E1 s t ⟨hcl,hst⟩,
      fun t1 t2 _ _ k => E2 t1 t2 ⟨Nat.le_trans k.1 hcl,k.2.1⟩⟩
  | some x =>
    cases ha
    have he := Aux.M8PartA.route he
    obtain ⟨hmax,hbx⟩ := bump_le_imp hl
    have hk1 : k1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hmax
    have hk2 : k2 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hmax
    have hr1 : ∀ x y, FLOOKUP r x = some y ∧ y ≠ x → ∀ z, exp_names rhs z → y ≠ z :=
      fun p q hp z hz => hr p q hp z (by rw [exp_names]; exact .inr (.inl hz))
    have hr2 : ∀ x y, FLOOKUP r x = some y ∧ y ≠ x → ∀ z, exp_names body z → y ≠ z :=
      fun p q hp z hz => hr p q hp z (by rw [exp_names]; exact .inr (.inr hz))
    by_cases hcond : mode ≠ KeepValue ∧ is_Fun (tree_exp a) ∧ maps_disjoint (tree_fvs a) b
    · obtain ⟨d1,n2,ds2,u2,hd1⟩ : ∃ d1 n2 ds2 u2, lower_exp mode b r (n,ds,u) a = (d1,n2,ds2,u2) := ⟨_,_,_,_,rfl⟩
      obtain ⟨y,n3,ds3,u3,hy⟩ : ∃ y n3 ds3 u3, choose_name b x (n2,ds2,u2) = (y,n3,ds3,u3) := ⟨_,_,_,_,rfl⟩
      simp only [lower_exp,if_pos hcond,hd1,hy] at he
      obtain ⟨mid,hmid,H1⟩ := h1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨ha1,ho.1,hc.1,hk1,hf,hg,hr1,.inl hd1⟩
      obtain ⟨f1,x1,v1,_⟩ := lift_annotated_state_properties ⟨ha1,ho.1,hk1,hf,.inl hd1⟩
      have hn2 : n ≤ n2 := x1.1
      obtain ⟨hn,hds,hy0,hu3,hfr⟩ := choose_name_fresh ⟨Nat.le_trans hbx hn2,f1,hy⟩
      subst ds3
      obtain ⟨_,_,x2,v2⟩ := Aux.M8PartA.step_name (d := d1) hbx hy ⟨hn2,f1⟩
      obtain ⟨hval,hfv⟩ := Aux.M8PartA.fun_value _ _ _ _ _ ha1 hcond.2.1
      have hck : check_exp_constructors mid.c d1 := lift_exp_constructors.2.1 _ _ _ _ _ _ _ _
        ⟨hd1,annotate_constructors.1 _ _ _ _ _ _ ⟨ha1,by rw [lift_global_decs_constructors _ _ _ hmid]; exact hc.1⟩⟩
      have hdecl := lift_constant_declared_value _ (annotate_value_sound.1 _ _ _ _ _ ⟨ha1,hval⟩)
        _ _ _ _ _ _ _ _ _ _ _ _ ⟨ha1,.inl hd1⟩
      obtain ⟨val',hp⟩ := value_ready_pure _ _ (lift_declared_value_ready _ _ hdecl base mid ⟨hmid,hck⟩)
      have hmid2 : lift_global_decs (REVERSE (Dlet NoLocs (Pvar y) d1::ds2)) base
          {mid with v := nsBind y val' mid.v} := by
        simp only [REVERSE,List.reverse_cons]
        exact (lift_global_decs_append_iff _ _ _ _).mpr ⟨mid,hmid,.valDecl hp hck .nil⟩
      have hr3 : ∀ p q, FLOOKUP (FUPDATE r (x,y)) p = some q ∧ q ≠ p → ∀ z, exp_names body z → q ≠ z := by
        rintro p q ⟨hpq,hne⟩ z hz
        by_cases hpx : p = x
        · subst p
          simp [FLOOKUP,FUPDATE] at hpq
          subst q
          rcases Aux.M8PartA.choose_shape hy with rfl|rfl
          · exact absurd rfl hne
          · exact bump_make_name (Nat.le_trans (annotate_all_name_bound.1 _ _ _ _ _ _ ⟨ha2,ho.2,hz⟩) (Nat.le_trans hk2 hn2))
        · exact hr2 p q ⟨by simpa [FLOOKUP,FUPDATE,hpx] using hpq,hne⟩ z hz
      have hk3 : k2 ≤ n3 := Nat.le_trans hk2 (Nat.le_trans hn2 hn)
      obtain ⟨last,hlast,H2⟩ := h2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨ha2,ho.2,hc.2,hk3,
        (show lift_state_fresh (n3,Dlet NoLocs (Pvar y) d1::ds2,u3) from hfr),hmid2,hr3,.inr he⟩
      obtain ⟨_,x3,v3,_⟩ := lift_annotated_state_properties ⟨ha2,ho.2,hk3,
        (show lift_state_fresh (n3,Dlet NoLocs (Pvar y) d1::ds2,u3) from hfr),.inr he⟩
      refine ⟨last,hlast,fun source locals hs => ?_⟩
      have Sm := lift_scope_decs_avoid ⟨hs,x1,v1,hg,hmid⟩
      refine ⟨lift_scope_decs_avoid ⟨lift_scope_decs_avoid ⟨Sm,x2,v2,hmid,hmid2⟩,x3,v3,hmid2,hlast⟩,?_⟩
      rintro s t g ⟨hcl,hst,gc,gl⟩
      haveI : Nonempty φ := ⟨s.ffi.ffi_state⟩
      have s1 := lift_scope_domain_subset (captures' := g1) ⟨fun z hz => Aux.M8PartA.union_dom.mpr (.inl hz),hs⟩
      have s0 := lift_scope_closed ⟨s1,hfv ▸ hcond.2.2⟩
      have E1 := (H1 source [] s0).2 s t mid ⟨hcl,hst,rfl,fun _ _ => rfl⟩
      rw [lift_pure_value_evaluates _ _ _ hp t] at E1
      rw [evaluate,(evalSem.fix_clock_evaluate s _ _ []).1]
      generalize hq : evaluate s source [rhs] = q at E1
      obtain ⟨s',res⟩ := q
      have hcs := evalSem.evaluate_clock.1 _ _ _ _ _ hq
      rcases E1 with h|⟨hs',hr'⟩
      · change res = _ at h
        subst res
        exact .inl rfl
      change lift_result_rel _ _ res (Rval [val']) at hr'
      rcases res with (_|⟨val,_|⟨_,_⟩⟩)|(_|_) <;> simp only [lift_result_rel,LIST_REL,and_false] at hr'
      have sub := lift_scope_domain_subset (captures' := fdomsub g2 x)
        ⟨fun z hz => Aux.M8PartA.union_dom.mpr (.inr hz),Sm⟩
      have dd : ∀ z, FDOM (fdomsub g2 x) z ↔ FDOM g2 z ∧ z ∉ [x] :=
        fun z => Aux.M8PartA.dom_delete (xs := [x])
      have hu23 : SUBSET (FDOM u2) (FDOM u3) := (choose_name_extends hy).2.1
      have hxu : FDOM u3 x := by
        rw [hu3]
        by_cases hxy : x = y <;> simp [FDOM,FUPDATE,hxy]
      have disc := lift_scope_discard_reserved_bindings (names := [x]) (n' := n3) (ds' := ds2) (used' := u3)
        ⟨sub,Aux.M8PartA.disj_intro (fun z hz => ((dd z).mp hz).2),hu23,
          fun z hz => by cases List.mem_singleton.mp hz; exact hxu,hn⟩
      obtain ⟨hl0,hne⟩ := lift_scope_choose_name ⟨sub,hy⟩
      have ren := lift_scope_rename_global_binding (ds' := Dlet NoLocs (Pvar y) d1::ds2) (value := val) (value' := val') ⟨disc,
        fun hz => (Aux.M8PartA.dom_delete.mp hz).2 List.mem_cons_self,hr'.1,hl0,
        fun z hz => hne z ⟨(dd z).mpr ⟨hz.1,by simpa using hz.2⟩,hz.2⟩,
        choose_name_renaming_wf ⟨Sm.1,f1,Nat.le_trans hbx hn2,hy⟩,fun _ hz => hz,choose_name_used hy,Nat.le_refl _,hfr⟩
      exact (H2 _ _ ren).2 s' t g ⟨Nat.le_trans hcs hcl,hs',gc,gl⟩
    · obtain ⟨d1,n2,ds2,u2,hd1⟩ : ∃ d1 n2 ds2 u2, lift_exp mode b r (n,ds,u) a = (d1,n2,ds2,u2) := ⟨_,_,_,_,rfl⟩
      obtain ⟨d2,s2,hd2⟩ : ∃ d2 s2, lift_exp mode (FUPDATE b (x,())) (fdomsub r x) (n2,ds2,u2) c = (d2,s2) := ⟨_,_,rfl⟩
      simp only [lower_exp,if_neg hcond,hd1,hd2,Prod.mk.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      obtain ⟨mid,hmid,ff,fn,H1⟩ := lift_sim_head clock D rhs ⟨h1,ha1,ho.1,hc.1,hk1,hf,hg,
        fun p q hp hz => hr1 p q hp q hz rfl,hd1⟩
      obtain ⟨last,hlast,H2⟩ := lift_bound_exp_simulation (names := [x]) (bound := b) (ren := r) clock D body h2
        ⟨ha2,ho.2,hc.2,Nat.le_trans hk2 fn,ff,⟨Nat.le_trans hbx fn,trivial⟩,hmid,fun p q hp z hz => by
          rcases hz with hz|hz
          · exact hr2 p q hp z hz
          · exact hr p q hp z (by rw [exp_names]; exact .inl (List.mem_singleton.mp hz)),hd2⟩
      obtain ⟨_,x2,v2,_⟩ := lift_annotated_state_properties ⟨ha2,ho.2,Nat.le_trans hk2 fn,ff,.inr hd2⟩
      refine ⟨last,hlast,fun source locals hs => ?_⟩
      obtain ⟨S2,K⟩ := H1 (fdomsub g2 x) _ _ hs
      obtain ⟨sf,T⟩ := K _ _ _ _ ⟨x2,v2,hlast⟩
      obtain ⟨_,B⟩ := H2 _ _ S2
      refine ⟨sf,?_⟩
      rintro s t g ⟨hcl,hst,gc,gl⟩
      refine lift_evaluate_let_refinement _ D s t source g (some x) (some x) rhs d1 body d2 ⟨T g ⟨gc,
        fun i hi => gl i (fun z hz => by rw [exp_free_names]; exact .inl (hi z hz))⟩ s t ⟨hcl,hst⟩,?_⟩
      rintro t1 t2 val val' ⟨q1,q2,hv⟩
      refine (B [(x,val)] [(x,val')] ⟨rfl,⟨rfl,hv⟩,trivial⟩).2 t1 t2 _ ⟨Nat.le_trans q1 hcl,q2,gc,fun i hi => ?_⟩
      exact lift_bound_lookup (bindings := [(x,val')]) (globals := g.v) (globals' := nsBindList locals last.v)
        (fvs := exp_free_names d2) ⟨rfl,fun i hi => gl i (fun z hz => by
          rw [exp_free_names]
          exact .inr ⟨(hi z hz).1,fun h => (hi z hz).2 (List.mem_singleton.mpr h)⟩)⟩ i hi

/- HOL4: lift_app_sim (:'ffi) clock D ⇒ ∀e. lift_exp_sim (:'ffi) clock D e -/
theorem lift_exp_sim_thm {φ : Type} (clock : Nat) (D : DR) :
  lift_app_sim (φ := φ) (itself.the_value : itself φ) clock D →
  ∀ e, lift_exp_sim (φ := φ) (itself.the_value : itself φ) clock D e := by
  intro ha e
  induction e using (_root_.measure (sizeOf : exp → Nat)).wf.induction with
  | h e ih =>
    change ∀ a : exp, sizeOf a < sizeOf e → _ at ih
    cases e with
    | Lit l => exact lift_exp_sim_lit clock D l
    | Open x y =>
      rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨_,ho,_⟩
      simp [source_dce.no_Open,every_exp,source_dce.is_Open] at ho
    | Ident i => exact lift_exp_sim_var clock D i
    | Raise a => exact lift_exp_sim_raise clock D a (ih a (by change sizeOf a < sizeOf (Raise a); simp))
    | Assert a sa => apply lift_exp_sim_assert; apply ih; simp <;> omega
    | Fun x a => apply lift_exp_sim_fun; apply ih; simp <;> omega
    | Con cn es | App op es =>
      first | apply lift_exp_sim_con | apply lift_exp_sim_app; refine ⟨ha,?_⟩
      intro a hm
      apply ih
      have := List.sizeOf_lt_of_mem hm
      simp <;> omega
    | Log o a b | Let o a b =>
      first | apply lift_exp_sim_log | apply lift_exp_sim_let
      constructor <;> apply ih <;> simp <;> omega
    | If a b c =>
      apply lift_exp_sim_if
      refine ⟨ih a ?_,ih b ?_,ih c ?_⟩ <;> simp <;> omega
    | Handle a ps | Mat a ps =>
      first | apply (lift_exp_sim_handle_mat clock D a ps _).1 | apply (lift_exp_sim_handle_mat clock D a ps _).2
      refine ⟨fun p b hm => ih b ?_,ih a ?_⟩
      · have := List.sizeOf_lt_of_mem hm
        simp at * <;> omega
      · simp <;> omega
    | Letrec fs a =>
      apply lift_exp_sim_letrec
      refine ⟨fun f x b hm => ih b ?_,ih a ?_⟩
      · have := List.sizeOf_lt_of_mem hm
        simp at * <;> omega
      · simp <;> omega
    | Tannot a ty | Lannot a ty =>
      have h := ih a (by simp <;> omega)
      unfold lift_exp_sim at *
      simp only [annotate_exp,source_dce.no_Open,every_exp,source_dce.is_Open,
        not_false_eq_true,true_and,check_exp_constructors,exp_names,evaluate] at h ⊢
      exact h

/- HOL4: lift_app_sim (:'ffi) clock D ⇒ ∀e. lift_exp_sim (:'ffi) clock D e -/
theorem lift_exp_simulation {φ : Type} (clock : Nat) (D : DR) :
  lift_app_sim (φ := φ) (itself.the_value : itself φ) clock D →
  ∀ e, lift_exp_sim (φ := φ) (itself.the_value : itself φ) clock D e := by
  exact lift_exp_sim_thm clock D

/- HOL4: lift_runtime_env R source target ∧ FDOM captures ⊆ FDOM used ∧
  (∀name. name ∈ FDOM captures ⇒ bump name 0 ≤ n) ⇒
  lift_scope R captures FEMPTY FEMPTY (n,[],used) source target [] -/
theorem lift_scope_initial : lift_runtime_env R source target ∧ SUBSET (FDOM captures) (FDOM used) ∧
  (∀ name, FDOM captures name → bump name 0 ≤ n) →
  lift_scope R captures FEMPTY FEMPTY (n,[],used) source target [] := by
  rintro ⟨⟨hc,_,hi⟩,hu,hn⟩
  have he : ∀ f, lift_env_rel R f FEMPTY source target :=
    fun _ => ⟨hc,fun m i => hi (Long m i),fun x _ => by rw [rename_var_empty]; exact hi _⟩
  refine ⟨⟨?_,?_⟩,he _,he _,?_,?_,?_,?_,?_⟩
  · simp [FEMPTY,FLOOKUP]
  · simp [FEMPTY,FLOOKUP]
  · simp
  · simp [FEMPTY,FDOM]
  · rintro x ⟨h,_⟩
    exact ⟨x,rename_var_empty,hu _ h⟩
  · rintro x k ⟨h,hk⟩ hx
    rw [rename_var_empty] at hx
    exact bump_make_name (Nat.le_trans (hn _ h) hk) («namespace».id.Short.inj hx).symm
  · intros; rfl

/- HOL4: annotate_exp t e = (tree,n,captures) ∧ lift_runtime_env R source target ⇒
  lift_scope R captures FEMPTY FEMPTY
    (bump_pat n p,[],bind_all (pat_bindings p) captures) source target [] -/
theorem initial_let_scope : annotate_exp t e = (tree,n,captures) ∧ lift_runtime_env R source target →
  lift_scope R captures FEMPTY FEMPTY (bump_pat n p,[],bind_all (pat_bindings p) captures)
    source target [] := by
  rintro ⟨ha,h⟩
  apply lift_scope_initial
  refine ⟨h,?_,?_⟩
  · rw [bind_all_domain]
    exact fun x hx => Or.inr hx
  · intro x hx
    exact Nat.le_trans (annotate_free_name_bound.1 _ _ _ _ _ _ ⟨ha,hx⟩) (bump_patterns_le.1 _ _)

/- HOL4: annotate_funs t funs = (trees,n,captures) ∧ lift_runtime_env R source target ⇒
  lift_scope R captures FEMPTY FEMPTY
    (n,[],bind_all (MAP FST funs) captures) source target [] -/
theorem initial_letrec_scope : annotate_funs t funs = (trees,n,captures) ∧ lift_runtime_env R source target →
  lift_scope R captures FEMPTY FEMPTY (n,[],bind_all (funs.map Prod.fst) captures) source target [] := by
  rintro ⟨ha,h⟩
  apply lift_scope_initial
  refine ⟨h,?_,?_⟩
  · rw [bind_all_domain]
    exact fun x hx => Or.inr hx
  · intro x hx
    exact annotate_free_name_bound.2.2.2 _ _ _ _ _ _ ⟨ha,hx⟩

/- HOL4: lift_app_sim (:'ffi) clock D ⇒
  ∀e pattern tree n captures compiled out_n ds used source target.
    annotate_exp [] e = (tree,n,captures) ∧ source_dce$no_Open e ∧
    check_exp_constructors source.c e ∧ lift_runtime_env lift_runtime_rel source target ∧
    lower_exp KeepValue str_empty FEMPTY
      (bump_pat n pattern,[],bind_all (pat_bindings pattern) captures) tree =
      (compiled,out_n,ds,used) ⇒
    ∃final.
      lift_global_decs (REVERSE ds) target final ∧
      ∀(s:'ffi evalSem$state) s'.
        s.clock ≤ clock ∧ lift_state_rel lift_runtime_rel D s s' ⇒
        lift_eval_refinement lift_runtime_rel D (LIST_REL lift_runtime_rel)
          (evaluate s source [e]) (evaluate s' final [compiled]) -/
theorem lower_let_simulation {φ : Type} (clock : Nat) (D : DR) :
  lift_app_sim (φ := φ) (itself.the_value : itself φ) clock D →
  ∀ e pattern tree n captures compiled out_n ds used source target,
    annotate_exp [] e = (tree,n,captures) ∧ source_dce.no_Open e ∧
    check_exp_constructors source.c e ∧ lift_runtime_env lift_runtime_rel source target ∧
    lower_exp KeepValue str_empty FEMPTY
      (bump_pat n pattern,[],bind_all (pat_bindings pattern) captures) tree =
      (compiled,out_n,ds,used) →
    ∃ final, lift_global_decs (REVERSE ds) target final ∧
      ∀ (s s' : evalSem.state φ),
        s.clock ≤ clock ∧ lift_state_rel lift_runtime_rel D s s' →
        lift_eval_refinement lift_runtime_rel D (LIST_REL lift_runtime_rel)
          (evaluate s source [e]) (evaluate s' final [compiled]) := by
  rintro app e p tree n f d m ys w a b ⟨ha,ho,hc,he,hl⟩
  obtain ⟨last,hg,H⟩ := lift_exp_simulation clock D app e tree n f KeepValue FEMPTY FEMPTY
    (bump_pat n p) [] (bind_all (pat_bindings p) f) d m ys w b b
    ⟨ha,ho,by rw [← he.1]; exact hc,bump_patterns_le.1 _ _,initial_let_state_fresh ha,.nil,
      by simp [FLOOKUP,FEMPTY],.inl hl⟩
  exact ⟨last,hg,fun s t h => (H a [] (initial_let_scope ⟨ha,he⟩)).2 s t last
    ⟨h.1,h.2,rfl,fun _ _ => rfl⟩⟩

/- HOL4: lift_eval_result_rel (lift_value_rel C E) D (LIST_REL (lift_value_rel C E))
    (evaluate (s:'ffi evalSem$state) env (REVERSE es))
    (evaluate s' env' (REVERSE es')) ∧
  (∀f f' arg arg'. C f f' ∧ lift_value_rel C E arg arg' ⇒
    OPTREL (λ(body_env,body) (body_env',body').
      ∀(t:'ffi evalSem$state) t'.
        t.clock < s.clock ∧ lift_state_rel (lift_value_rel C E) D t t' ⇒
        lift_eval_refinement (lift_value_rel C E) D (LIST_REL (lift_value_rel C E))
          (evaluate t body_env [body]) (evaluate t' body_env' [body']))
      (do_opapp [f,arg]) (do_opapp [f',arg'])) ⇒
  lift_eval_refinement (lift_value_rel C E) D (LIST_REL (lift_value_rel C E))
    (evaluate s env [App Opapp es]) (evaluate s' env' [App Opapp es']) -/
theorem lift_evaluate_app_refinement {φ : Type} (C : VR) (E : EnvV → EnvV → Prop) (D : DR)
    (s s' : evalSem.state φ) (env env' : sem_env v) (es es' : List exp) :
  lift_eval_result_rel (lift_value_rel C E) D (LIST_REL (lift_value_rel C E))
    (evaluate s env (REVERSE es)) (evaluate s' env' (REVERSE es')) ∧
  (∀ f f' arg arg', C f f' ∧ lift_value_rel C E arg arg' →
    OPTREL (fun (x y : EnvV × exp) => ∀ (t t' : evalSem.state φ),
      t.clock < s.clock ∧ lift_state_rel (lift_value_rel C E) D t t' →
      lift_eval_refinement (lift_value_rel C E) D (LIST_REL (lift_value_rel C E))
        (evaluate t x.1 [x.2]) (evaluate t' y.1 [y.2]))
      (do_opapp [f,arg]) (do_opapp [f',arg'])) →
  lift_eval_refinement (lift_value_rel C E) D (LIST_REL (lift_value_rel C E))
    (evaluate s env [App Opapp es]) (evaluate s' env' [App Opapp es']) := by
  rintro ⟨h,hk⟩
  haveI : Nonempty φ := ⟨s.ffi.ffi_state⟩
  obtain ⟨t,r,u,q,he,hf,hs,hh⟩ := Aux.M8PartA.outcome h
  have hc := evalSem.evaluate_clock.1 _ _ _ _ _ he
  rw [evaluate,evaluate,(evalSem.fix_clock_evaluate s _ _ []).1,
    (evalSem.fix_clock_evaluate s' _ _ []).1,he,hf]
  rcases hh with ⟨xs,ys,rfl,rfl,hl⟩|⟨x,y,rfl,rfl,hr⟩|⟨a,rfl,rfl⟩
  · simp only [if_true]
    have ho := lift_value_rel_opapp C E _ _ _ ⟨hk,Aux.M8PartA.rel_rev hl⟩
    generalize do_opapp (REVERSE xs) = a at *
    generalize do_opapp (REVERSE ys) = b at *
    rcases a with _|⟨e1,b1⟩ <;> rcases b with _|⟨e2,b2⟩ <;> simp only [OPTREL] at ho
    · exact .inl rfl
    · dsimp only
      rw [← hs.1]
      split
      · exact .inr ⟨hs,rfl⟩
      · rename_i hz
        refine ho (dec_clock t) (dec_clock u) ⟨?_,lift_state_rel_dec_clock hs⟩
        have : (dec_clock t).clock = t.clock - 1 := rfl
        omega
  · exact .inr ⟨hs,hr⟩
  · exact .inr ⟨hs,rfl⟩

/- HOL4: lift_eval_result_rel (lift_value_rel C E) D (LIST_REL (lift_value_rel C E))
    (evaluate (s:'ffi evalSem$state) env (REVERSE es))
    (evaluate s' env' (REVERSE es')) ∧
  (∀f f' arg arg'. C f f' ∧ lift_value_rel C E arg arg' ⇒
    OPTREL (λ(body_env,body) (body_env',body').
      ∀(t:'ffi evalSem$state) t'.
        t.clock < s.clock ∧ lift_state_rel (lift_value_rel C E) D t t' ⇒
        lift_eval_refinement (lift_value_rel C E) D (LIST_REL (lift_value_rel C E))
          (evaluate t body_env [body]) (evaluate t' body_env' [body']))
      (do_opapp [f,arg]) (do_opapp [f',arg'])) ⇒
  lift_eval_refinement (lift_value_rel C E) D (LIST_REL (lift_value_rel C E))
    (evaluate s env [App (ThunkOp ForceThunk) es]) (evaluate s' env' [App (ThunkOp ForceThunk) es']) -/
theorem lift_evaluate_force_refinement {φ : Type} (C : VR) (E : EnvV → EnvV → Prop) (D : DR)
    (s s' : evalSem.state φ) (env env' : sem_env v) (es es' : List exp) :
  lift_eval_result_rel (lift_value_rel C E) D (LIST_REL (lift_value_rel C E))
    (evaluate s env (REVERSE es)) (evaluate s' env' (REVERSE es')) ∧
  (∀ f f' arg arg', C f f' ∧ lift_value_rel C E arg arg' →
    OPTREL (fun (x y : EnvV × exp) => ∀ (t t' : evalSem.state φ),
      t.clock < s.clock ∧ lift_state_rel (lift_value_rel C E) D t t' →
      lift_eval_refinement (lift_value_rel C E) D (LIST_REL (lift_value_rel C E))
        (evaluate t x.1 [x.2]) (evaluate t' y.1 [y.2]))
      (do_opapp [f,arg]) (do_opapp [f',arg'])) →
  lift_eval_refinement (lift_value_rel C E) D (LIST_REL (lift_value_rel C E))
    (evaluate s env [App (ThunkOp ForceThunk) es]) (evaluate s' env' [App (ThunkOp ForceThunk) es']) := by
  rintro ⟨h,hk⟩
  haveI : Nonempty φ := ⟨s.ffi.ffi_state⟩
  obtain ⟨t,r,u,q,he,hf,hs,hh⟩ := Aux.M8PartA.outcome h
  have hc := evalSem.evaluate_clock.1 _ _ _ _ _ he
  rw [evaluate,evaluate,(evalSem.fix_clock_evaluate s _ _ []).1,
    (evalSem.fix_clock_evaluate s' _ _ []).1,he,hf]
  rcases hh with ⟨xs,ys,rfl,rfl,hl⟩|⟨x,y,rfl,rfl,hr⟩|⟨a,rfl,rfl⟩
  · simp only [reduceCtorEq,if_false,if_true]
    have hv := Aux.M8PartA.rel_rev hl
    have hd := lift_value_rel_dest_thunk C E _ _ _ _ ⟨hs.2.2.2.2.2.2,hv⟩
    generalize dest_thunk (REVERSE xs) t.refs = a at *
    generalize dest_thunk (REVERSE ys) u.refs = b at *
    rcases a with _|_|⟨m,f⟩ <;> rcases b with _|_|⟨m',f'⟩ <;>
      simp only [lift_thunk_result_rel] at hd <;> try contradiction
    · exact .inl rfl
    · exact .inl rfl
    obtain ⟨rfl,hd⟩ := hd
    cases m with
    | Evaluated => exact .inr ⟨hs,hd,trivial⟩
    | NotEvaluated =>
      have hu : lift_value_rel C E (Conv none []) (Conv none []) :=
        (lift_value_rel_cases_l.2.2.1 _ _ _ _ _).mpr ⟨[],rfl,trivial⟩
      have ho := lift_value_rel_opapp C E _ [f,Conv none []] [f',Conv none []] ⟨hk,hd,hu,trivial⟩
      dsimp only
      generalize do_opapp [f,Conv none []] = a at *
      generalize do_opapp [f',Conv none []] = b at *
      rcases a with _|⟨e1,b1⟩ <;> rcases b with _|⟨e2,b2⟩ <;> simp only [OPTREL] at ho
      · exact .inl rfl
      · dsimp only
        rw [← hs.1]
        split
        · exact .inr ⟨hs,rfl⟩
        · rename_i hz
          have hlt : (dec_clock t).clock = t.clock - 1 := rfl
          obtain ⟨t2,r2,u2,q2,he2,hf2,_,hh2⟩ := lift_eval_refinement_single
            (ho (dec_clock t) (dec_clock u) ⟨by omega,lift_state_rel_dec_clock hs⟩)
          rw [he2,hf2]
          rcases hh2 with rfl|⟨hs2,⟨x,y,rfl,rfl,hr⟩|⟨x,y,rfl,rfl,hr⟩|⟨a,rfl,rfl⟩⟩
          · exact .inl rfl
          · have hup := lift_value_rel_update_thunk C E _ _ _ _ _ _
              ⟨hs2.2.2.2.2.2.2,hv,(show LIST_REL (lift_value_rel C E) [x] [y] from ⟨hr,trivial⟩)⟩
            dsimp only
            generalize update_thunk (REVERSE xs) t2.refs [x] = a at *
            generalize update_thunk (REVERSE ys) u2.refs [y] = b at *
            cases a <;> cases b <;> simp only [OPTREL] at hup
            · exact .inl rfl
            · obtain ⟨hc,hffi,ho,hn,hx,hD,hrefs⟩ := hs2
              exact .inr ⟨⟨hc,hffi,ho,hn,hx,hD,hup⟩,hr,trivial⟩
          · exact .inr ⟨hs2,hr⟩
          · exact .inr ⟨hs2,rfl⟩
  · exact .inr ⟨hs,hr⟩
  · exact .inr ⟨hs,rfl⟩

/- HOL4: (op = Opapp ∨ op = ThunkOp ForceThunk) ∧
  lift_eval_result_rel lift_runtime_rel D (LIST_REL lift_runtime_rel)
    (evaluate (s:'ffi evalSem$state) env (REVERSE es))
    (evaluate s' env' (REVERSE es')) ∧
  (∀source arg body target body' value value'.
    lift_function_certificate lift_runtime_rel source arg body target body' ∧
    lift_runtime_rel value value' ⇒
    lift_body_refinement D s (source with v := nsBind arg value source.v) body
      (target with v := nsBind arg value' target.v) body') ∧
  (∀source funs target funs' ren name name' arg body body' value value'.
    lift_rec_certificate lift_runtime_rel source funs target funs' ren ∧
    rename_var ren (Short name) = (Short name':(mlstring,mlstring) id) ∧
    find_recfun name funs = SOME (arg,body) ∧
    find_recfun name' funs' = SOME (arg,body') ∧ lift_runtime_rel value value' ⇒
    lift_body_refinement D s
      (source with v := nsBind arg value (build_rec_env funs source source.v)) body
      (target with v := nsBind arg value' (build_rec_env funs' target target.v)) body') ∧
  (∀source target body. lift_runtime_env lift_runtime_rel source target ⇒
    lift_body_refinement D s source body target body) ⇒
  lift_eval_refinement lift_runtime_rel D (LIST_REL lift_runtime_rel)
    (evaluate s env [App op es]) (evaluate s' env' [App op es']) -/
theorem lift_evaluate_runtime_call_refinement {φ : Type} (clock : Nat) (D : DR) (s s' : evalSem.state φ) (env env' : sem_env v) (op : ast.op) (es es' : List exp) :
  (op = Opapp ∨ op = ThunkOp ForceThunk) ∧
  lift_eval_result_rel lift_runtime_rel D (LIST_REL lift_runtime_rel)
    (evaluate s env (REVERSE es)) (evaluate s' env' (REVERSE es')) ∧
  (∀ source arg body target body' value value',
    lift_function_certificate lift_runtime_rel source arg body target body' ∧ lift_runtime_rel value value' →
    lift_body_refinement D s {source with v := nsBind arg value source.v} body
      {target with v := nsBind arg value' target.v} body') ∧
  (∀ source funs target funs' ren name name' arg body body' value value',
    lift_rec_certificate lift_runtime_rel source funs target funs' ren ∧
    rename_var ren (Short name) = (Short name' : IdN) ∧
    find_recfun name funs = some (arg,body) ∧ find_recfun name' funs' = some (arg,body') ∧
    lift_runtime_rel value value' →
    lift_body_refinement D s
      {source with v := nsBind arg value (build_rec_env funs source source.v)} body
      {target with v := nsBind arg value' (build_rec_env funs' target target.v)} body') ∧
  (∀ source target body, lift_runtime_env lift_runtime_rel source target →
    lift_body_refinement D s source body target body) →
  lift_eval_refinement lift_runtime_rel D (LIST_REL lift_runtime_rel)
    (evaluate s env [App op es]) (evaluate s' env' [App op es']) := by
  rintro ⟨ho,h,h1,h2,h3⟩
  have hk := lift_runtime_rel_opapp (fun x y => lift_body_refinement D s x.1 x.2 y.1 y.2) ⟨h1,h2,h3⟩
  have ha := lift_evaluate_app_refinement (lift_closure_certificate lift_runtime_rel) (lift_runtime_env lift_runtime_rel)
    D s s' env env' es es'
  have hf := lift_evaluate_force_refinement (lift_closure_certificate lift_runtime_rel) (lift_runtime_env lift_runtime_rel)
    D s s' env env' es es'
  rw [lift_runtime_rel_value_rel] at ha hf
  have hb : ∀ f f' arg arg', lift_closure_certificate lift_runtime_rel f f' ∧ lift_runtime_rel arg arg' →
      OPTREL (fun (x y : EnvV × exp) => ∀ (t t' : evalSem.state φ),
        t.clock < s.clock ∧ lift_state_rel lift_runtime_rel D t t' →
        lift_eval_refinement lift_runtime_rel D (LIST_REL lift_runtime_rel)
          (evaluate t x.1 [x.2]) (evaluate t' y.1 [y.2]))
        (do_opapp [f,arg]) (do_opapp [f',arg']) :=
    fun f f' a b hh => hk _ _ ⟨lift_closure_certificate_runtime_rel hh.1,hh.2,trivial⟩
  rcases ho with rfl|rfl
  · exact ha ⟨h,hb⟩
  · exact hf ⟨h,hb⟩

/- HOL4: lift_app_sim (:'ffi) clock D ⇒
  ∀source arg body target body' value value' (caller:'ffi evalSem$state).
    caller.clock ≤ clock + 1 ∧
    lift_function_certificate lift_runtime_rel source arg body target body' ∧
    lift_runtime_rel value value' ⇒
    lift_body_refinement D caller (source with v := nsBind arg value source.v) body
      (target with v := nsBind arg value' target.v) body' -/
theorem lift_function_certificate_body_refinement {φ : Type} (clock : Nat) (D : DR) :
  lift_app_sim (φ := φ) (itself.the_value : itself φ) clock D →
  ∀ source arg body target body' value value' (caller : evalSem.state φ),
    caller.clock ≤ clock + 1 ∧ lift_function_certificate lift_runtime_rel source arg body target body' ∧
    lift_runtime_rel value value' →
    lift_body_refinement D caller {source with v := nsBind arg value source.v} body
      {target with v := nsBind arg value' target.v} body' := by
  rintro app a x e t d v w caller ⟨hk,hc,hv⟩ s s' ⟨hl,hs⟩
  obtain ⟨tree,k,f,b,r,n,ds,u,m,ys,z,base,ini,last,ls,ha,ho,he,hx,hk',hf,hb,hg,hg',ht,hi,_,sc,hr⟩ := hc
  rw [lift_scope_constructors sc,lift_global_decs_constructors _ _ _ hg] at he
  obtain ⟨fin,hfin,H⟩ := lift_exp_simulation clock D app e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ⟨ha,ho,he,hk',hf,hg,fun p q hp y hy =>
      hr p q ⟨Aux.M8PartA.ren_lookup (names := [x]) hp.1,hp.2⟩ y (.inl hy),lift_function_body_routes hb⟩
  have eq := lift_global_decs_deterministic _ _ _ hfin _ hg'
  subst fin
  have sc' := lift_scope_bind (captures := f) ⟨sc,hv,hx,by
    rintro p ⟨_,hne⟩ h
    simp only [rename_var] at h
    cases hh : FLOOKUP r p <;> rw [hh] at h <;> cases h
    · exact hne rfl
    · exact hr p _ ⟨hh,Ne.symm hne⟩ _ (.inr rfl) rfl⟩
  refine (H _ _ sc').2 s s' _ ⟨by omega,hs,ht,fun i h => ?_⟩
  exact lift_bound_lookup (bindings := [(x,w)]) (globals := t.v) (globals' := nsBindList ls last.v)
    (fvs := exp_free_names d) ⟨rfl,fun i hi' => hi i (fun y hy =>
      ⟨(hi' y hy).1,fun h => (hi' y hy).2 (List.mem_singleton.mpr h)⟩)⟩ i h

/- HOL4: lift_scope R (delete_all names captures) bound ren (n,ds,used) source global locals ∧
  MAP FST bindings = names ∧ MAP FST bindings' = names' ∧
  lift_env_rel R captures ren (source with v := nsBindList bindings source.v)
    (global with v := nsBindList (bindings' ++ locals) global.v) ∧
  (∀mapped. MEM mapped names' ⇒
    ∃original. MEM original names ∧
      rename_var ren (Short original) = (Short mapped:(mlstring,mlstring) id)) ∧
  (∀name mapped. name ∈ FDOM captures ∧
    rename_var ren (Short name) = (Short mapped:(mlstring,mlstring) id) ⇒
    (MEM name names ⇔ MEM mapped names')) ∧
  (∀name k. MEM name names' ∧ n ≤ k ⇒ name ≠ make_name k) ⇒
  lift_scope R captures (bind_all names bound) ren (n,ds,used)
    (source with v := nsBindList bindings source.v) global (bindings' ++ locals) -/
theorem lift_scope_renamed_local_bindings : lift_scope R (delete_all names captures) bound ren (n,ds,used) source global locals ∧
  bindings.map Prod.fst = names ∧ bindings'.map Prod.fst = names' ∧
  lift_env_rel R captures ren {source with v := nsBindList bindings source.v}
    {global with v := nsBindList (bindings' ++ locals) global.v} ∧
  (∀ mapped, mapped ∈ names' → ∃ original, original ∈ names ∧
    rename_var ren (Short original) = (Short mapped : IdN)) ∧
  (∀ name mapped, FDOM captures name ∧
    rename_var ren (Short name) = (Short mapped : IdN) →
    (name ∈ names ↔ mapped ∈ names')) ∧
  (∀ name k, name ∈ names' ∧ n ≤ k → name ≠ make_name k) →
  lift_scope R captures (bind_all names bound) ren (n,ds,used)
    {source with v := nsBindList bindings source.v} global (bindings' ++ locals) := by
  rintro ⟨⟨hw,_,hg,hls,hbo,hu,hk,hkk⟩,rfl,rfl,he,hm,hi,hf⟩
  refine ⟨hw,he,⟨hg.1,?_,?_⟩,?_,?_,?_,?_,?_⟩
  · intro m i
    simp only [namespaceProps.nsBindList_long_lookup]
    exact hg.2.1 m i
  · intro x hx
    obtain ⟨h1,h2⟩ := Aux.M8PartA.dom_restrict.mp hx
    have h3 : x ∉ bindings.map Prod.fst := fun h => h2 (Aux.M8PartA.dom_bind.mpr (.inl h))
    rw [Aux.M8PartA.bind_short,Aux.M8PartA.alook_none.mpr h3]
    exact hg.2.2 x (Aux.M8PartA.dom_restrict.mpr ⟨Aux.M8PartA.dom_delete.mpr ⟨h1,h3⟩,
      fun h => h2 (Aux.M8PartA.dom_bind.mpr (.inr h))⟩)
  · intro x v h
    rcases List.mem_append.mp h with h|h
    · obtain ⟨z,hz,hr⟩ := hm x (List.mem_map.mpr ⟨_,h,rfl⟩)
      exact .inr ⟨z,Aux.M8PartA.dom_bind.mpr (.inl hz),hr⟩
    · rcases hls x v h with hu|⟨z,hz,hr⟩
      · exact .inl hu
      · exact .inr ⟨z,Aux.M8PartA.dom_bind.mpr (.inr hz),hr⟩
  · rintro x y ⟨hx,hb,hr⟩
    rw [Aux.M8PartA.alook_append]
    cases h : ALOOKUP bindings' y with
    | some => trivial
    | none =>
      have hn := mt (hi x y ⟨hx,hr⟩).mp (Aux.M8PartA.alook_none.mp h)
      exact hbo x y ⟨Aux.M8PartA.dom_delete.mpr ⟨hx,hn⟩,(Aux.M8PartA.dom_bind.mp hb).resolve_left hn,hr⟩
  · rintro x ⟨hx,hb⟩
    exact hu x ⟨Aux.M8PartA.dom_delete.mpr ⟨hx,fun h => hb (Aux.M8PartA.dom_bind.mpr (.inl h))⟩,
      fun h => hb (Aux.M8PartA.dom_bind.mpr (.inr h))⟩
  · rintro x k ⟨hx,hn⟩ hr
    exact hf _ _ ⟨(hi _ _ ⟨hx,hr⟩).mp (by
      apply Classical.byContradiction
      intro h
      exact hk _ _ ⟨Aux.M8PartA.dom_delete.mpr ⟨hx,h⟩,hn⟩ hr),hn⟩ rfl
  · intro k hn
    rw [Aux.M8PartA.alook_append,Aux.M8PartA.alook_none.mpr (fun h => hf _ _ ⟨h,hn⟩ rfl)]
    exact hkk k hn

/- HOL4: lift_rec_certificate lift_runtime_rel source funs target funs' ren ∧
  annotate_funs [] funs = (trees,limit,captures) ∧
  lift_scope lift_runtime_rel (delete_all (MAP FST funs) captures) bound ren
    (n,ds,used) source global locals ∧
  (∀name k. MEM name (MAP FST funs') ∧ n ≤ k ⇒ name ≠ make_name k) ⇒
  lift_scope lift_runtime_rel captures (bind_all (MAP FST funs) bound) ren
    (n,ds,used) (source with v := build_rec_env funs source source.v) global
    (MAP (λname. (name,Recclosure target funs' name)) (MAP FST funs') ++ locals) -/
theorem lift_scope_rec_bindings : lift_rec_certificate lift_runtime_rel source funs target funs' ren ∧
  annotate_funs [] funs = (trees,limit,captures) ∧
  lift_scope lift_runtime_rel (delete_all (funs.map Prod.fst) captures) bound ren
    (n,ds,used) source global locals ∧
  (∀ name k, name ∈ funs'.map Prod.fst ∧ n ≤ k → name ≠ make_name k) →
  lift_scope lift_runtime_rel captures (bind_all (funs.map Prod.fst) bound) ren
    (n,ds,used) {source with v := build_rec_env funs source source.v} global
    (((funs'.map Prod.fst).map (fun name => (name,Recclosure target funs' name))) ++ locals) := by
  rintro ⟨hc,ha,hs,hf⟩
  have he := lift_rec_certificate_capture_env ⟨hc,ha,hs.2.1⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,ht,_,_,_,hr,_,_,_,_,_,_,_,_,_,hm,_⟩ := hc
  rw [ha] at ht
  cases ht
  rw [Aux.M8PartA.rec_bindings]
  apply lift_scope_renamed_local_bindings
  refine ⟨hs,by simp [Function.comp_def],by simp [Function.comp_def],?_,?_,hm,hf⟩
  · rw [Aux.M8PartA.rec_bindings,Aux.M8PartA.rec_bindings] at he
    simp only [nsBindList,FOLDR,List.foldr_append] at he ⊢
    exact he
  · revert hr
    generalize funs.map Prod.fst = xs
    generalize funs'.map Prod.fst = ys
    intro hr
    induction xs generalizing ys with
    | nil => cases ys <;> simp_all [LIST_REL]
    | cons x xs ih =>
      cases ys with
      | nil => cases hr
      | cons y ys =>
        intro z hz
        rcases List.mem_cons.mp hz with rfl|hh
        · exact ⟨x,List.mem_cons_self,hr.1⟩
        · obtain ⟨a,ha,he⟩ := ih ys hr.2 z hh
          exact ⟨a,List.mem_cons_of_mem _ ha,he⟩

/- HOL4: lift_renaming_wf ren used ∧ lift_state_fresh (n,ds,used) ∧
  EVERY (λname. bump name 0 ≤ n) names ∧
  LIST_REL (λname mapped.
    rename_var ren (Short name) = (Short mapped:(mlstring,mlstring) id)) names names' ⇒
  ∀mapped k. MEM mapped names' ∧ n ≤ k ⇒ mapped ≠ make_name k -/
theorem lift_renamed_names_fresh : lift_renaming_wf ren used ∧ lift_state_fresh (n,ds,used) ∧
  EVERY (fun name => bump name 0 ≤ n) names ∧
  LIST_REL (fun name mapped => rename_var ren (Short name) = (Short mapped : IdN)) names names' →
  ∀ mapped k, mapped ∈ names' ∧ n ≤ k → mapped ≠ make_name k := by
  rintro ⟨hw,hf,ha,hr⟩
  induction names generalizing names' with
  | nil =>
    cases names' with
    | nil => simp
    | cons => cases hr
  | cons x xs ih =>
    cases names' with
    | nil => cases hr
    | cons y ys =>
      rintro z k ⟨hz,hk⟩ h
      rcases List.mem_cons.mp hz with rfl|ht
      · rcases rename_var_used_or_original ⟨hw,hr.1⟩ with rfl|hu
        · exact bump_make_name (Nat.le_trans ha.1 hk) h.symm
        · change (FLOOKUP used _).isSome at hu
          rw [h,show FLOOKUP used (make_name k) = none from hf k hk] at hu
          cases hu
      · exact ih ha.2 hr.2 z k ⟨ht,hk⟩ h

/- HOL4: lift_rec_certificate R source funs target funs' ren ∧ index < LENGTH funs ⇒
  ∃bound base tree limit captures before after before_env after_env final locals
    group_trees group_limit group_captures.
    annotate_exp [] (SND (SND (EL index funs))) = (tree,limit,captures) ∧
    limit ≤ FST before ∧ bump (FST (SND (EL index funs))) 0 ≤ FST before ∧
    lift_function_body (bind_all (MAP FST funs) bound) ren before
      (FST (SND (EL index funs))) tree = (SND (SND (EL index funs')),after) ∧
    lift_state_fresh before ∧ lift_state_fresh after ∧
    lift_state_decs_avoid before after ∧
    lift_global_decs (REVERSE (FST (SND before))) base before_env ∧
    lift_global_decs (REVERSE (FST (SND after))) base after_env ∧
    annotate_funs [] funs = (group_trees,group_limit,group_captures) ∧
    FDOM (fdomsub captures (FST (SND (EL index funs)))) ⊆ FDOM group_captures ∧
    lift_env_rel R (delete_all (MAP FST funs) group_captures) ren source
      (before_env with v := nsBindList locals before_env.v) ∧
    lift_env_rel R (delete_all (MAP FST funs) group_captures) ren source
      (after_env with v := nsBindList locals after_env.v) ∧
    target.c = final.c ∧
    (∀id. (∀name. id = Short name ⇒
        name ∈ exp_free_names_funs funs' DIFF set (MAP FST funs')) ⇒
      nsLookup target.v id = nsLookup (nsBindList locals final.v) id) ∧
    (∀bindings id. (∀name. id = Short name ⇒
        name ∈ FDOM (SND (SND after)) ∨ IS_SOME (ALOOKUP bindings name)) ⇒
      nsLookup (nsBindList bindings final.v) id =
        nsLookup (nsBindList bindings after_env.v) id) ∧
    lift_scope R (delete_all (MAP FST funs) group_captures) bound ren before
      source before_env locals ∧
    EVERY (λ(f,x,e). source_dce$no_Open e ∧ check_exp_constructors source.c e) funs ∧
    (∀name renamed. FLOOKUP ren name = SOME renamed ∧ renamed ≠ name ⇒
      renamed ∉ exp_names_funs funs) ∧
    (∀name k. MEM name (MAP FST funs') ∧ FST before ≤ k ⇒ name ≠ make_name k) -/
theorem lift_rec_certificate_body_scope_trace :
  lift_rec_certificate R source funs target funs' ren ∧ index < LENGTH funs →
  ∃ (bound : Names) (base : EnvV) (tree : lift_tree) (limit : Nat) (captures : Names)
    (before after : St) (before_env after_env final : EnvV) (locals : List (varN × v))
    (group_trees : List lift_tree) (group_limit : Nat) (group_captures : Names),
    annotate_exp [] (Prod.snd (Prod.snd (EL index funs))) = (tree,limit,captures) ∧
    limit ≤ Prod.fst before ∧
    bump (Prod.fst (Prod.snd (EL index funs))) 0 ≤ Prod.fst before ∧
    lift_function_body (bind_all (funs.map Prod.fst) bound) ren before
      (Prod.fst (Prod.snd (EL index funs))) tree =
      (Prod.snd (Prod.snd (EL index funs')),after) ∧
    lift_state_fresh before ∧ lift_state_fresh after ∧ lift_state_decs_avoid before after ∧
    lift_global_decs (REVERSE (Prod.fst (Prod.snd before))) base before_env ∧
    lift_global_decs (REVERSE (Prod.fst (Prod.snd after))) base after_env ∧
    annotate_funs [] funs = (group_trees,group_limit,group_captures) ∧
    SUBSET (FDOM (fdomsub captures (Prod.fst (Prod.snd (EL index funs)))))
      (FDOM group_captures) ∧
    lift_env_rel R (delete_all (funs.map Prod.fst) group_captures) ren source
      {before_env with v := nsBindList locals before_env.v} ∧
    lift_env_rel R (delete_all (funs.map Prod.fst) group_captures) ren source
      {after_env with v := nsBindList locals after_env.v} ∧
    target.c = final.c ∧
    (∀ id, (∀ name, id = Short name →
      name ∈ DIFF (exp_free_names_funs funs') (LIST_TO_SET (funs'.map Prod.fst))) →
      nsLookup target.v id = nsLookup (nsBindList locals final.v) id) ∧
    (∀ bindings id, (∀ name, id = Short name →
      name ∈ FDOM (Prod.snd (Prod.snd after)) ∨ IS_SOME (ALOOKUP bindings name)) →
      nsLookup (nsBindList bindings final.v) id =
        nsLookup (nsBindList bindings after_env.v) id) ∧
    lift_scope R (delete_all (funs.map Prod.fst) group_captures) bound ren before
      source before_env locals ∧
    EVERY (fun z => source_dce.no_Open z.2.2 ∧
      check_exp_constructors source.c z.2.2) funs ∧
    (∀ name renamed, FLOOKUP ren name = some renamed ∧ renamed ≠ name →
      renamed ∉ exp_names_funs funs) ∧
    (∀ name k, name ∈ funs'.map Prod.fst ∧ Prod.fst before ≤ k →
      name ≠ make_name k) := by
  rintro ⟨hc,hi⟩
  have len := Aux.PartB_LIST_REL_length _ _ _ (lift_rec_certificate_function_names hc)
  obtain ⟨ts,k,f,b,n,ds,u,m,ys,w,base,ini,last,ls,ha,ho,_,_,hr,hk,hf,hl,hg,hg',ht,hi',_,hs,_,_,hn⟩ := hc
  have hno : EVERY (fun z => source_dce.no_Open z.2.2) funs := Aux.M8PartA.every_mono (fun _ h => h.1) ho
  have htB := annotate_tree_names_bounded.2.2.2 _ _ _ _ _ ⟨ha,hno⟩
  obtain ⟨l,c,hann,hlim,harg,hu⟩ := annotate_funs_body _ _ _ _ _ _ ⟨ha,hi⟩
  let pairs := ZIP (funs'.map Prod.fst,funs.map (fun x => x.2.1))
  have hz := Aux.M8PartA.zip_both (funs'.map Prod.fst) (funs.map (fun x => x.2.1))
    (by simpa [LENGTH] using len)
  have hp : LENGTH pairs = LENGTH funs := by
    simpa [LENGTH,pairs] using congrArg List.length hz.2
  have hpi : index < LENGTH pairs := by rw [hp]; exact hi
  have harg' : (EL index pairs).2 = (EL index funs).2.1 := by
    rw [Aux.PartB_EL_eq _ _ hpi,Aux.PartB_EL_eq _ _ hi]
    have hh : pairs.map Prod.snd = funs.map (fun x => x.2.1) := hz.2
    have H := congrArg (fun xs => xs[index]?) hh
    simpa [List.getElem?_map,List.getElem?_eq_getElem hpi,List.getElem?_eq_getElem hi] using H
  obtain ⟨⟨n0,d0,u0⟩,⟨n1,d1,u1⟩,g0,g1,_,hb,hx,_,hf0,hf1,hd0,hd1,_,hg0,hg1,hlk⟩ :=
    lift_funs_body_trace_lookup (index := index) ⟨hl,
      by rw [annotate_LENGTH.2.2 _ _ _ _ _ ha]; exact Nat.le_of_eq hp,hpi,htB,hk,hf,hg'⟩
  rw [harg'] at hb
  have hs0 := lift_scope_decs_avoid ⟨hs,hx,hd0,hg,hg0⟩
  have hs1 := lift_scope_decs_avoid ⟨hs0,lift_function_body_state_extends hb,hd1,hg0,hg1⟩
  have hkn := Nat.le_trans hk hx.1
  refine ⟨b,base,_,l,c,_,_,g0,g1,last,ls,ts,k,f,hann,Nat.le_trans hlim hkn,
    Nat.le_trans harg hkn,hb,hf0,hf1,hd1,hg0,hg1,ha,hu,hs0.2.1,hs1.2.1,ht,hi',hlk,hs0,ho,
    fun x y h hy => hn x y h y hy rfl,?_⟩
  apply lift_renamed_names_fresh ⟨hs0.1,hf0,?_,hr⟩
  apply (Aux.PartB_EVERY_iff _ _).mpr
  exact fun x h => Nat.le_trans (annotate_all_name_bound.2.2.2 _ _ _ _ _ _
    ⟨ha,hno,recursive_names_all_names _ _ h⟩) hkn

/- HOL4: lift_rec_certificate lift_runtime_rel source funs target funs' ren ∧
  annotate_funs [] funs = (trees,limit,group_captures) ∧
  lift_scope lift_runtime_rel (delete_all (MAP FST funs) group_captures) bound ren
    (n,ds,used) source global locals ∧
  FDOM (fdomsub captures arg) ⊆ FDOM group_captures ∧
  arg ∈ exp_names_funs funs ∧ bump arg 0 ≤ n ∧
  (∀name k. MEM name (MAP FST funs') ∧ n ≤ k ⇒ name ≠ make_name k) ∧
  lift_runtime_rel value value' ⇒
  lift_scope lift_runtime_rel captures ((bind_all (MAP FST funs) bound) |+ (arg,()))
    (fdomsub ren arg) (n,ds,used)
    (source with v := nsBind arg value (build_rec_env funs source source.v)) global
    [HOL4 proof text removed]
      [HOL4 proof text removed] -/
theorem lift_rec_certificate_bind_body_scope : lift_rec_certificate lift_runtime_rel source funs target funs' ren ∧
  annotate_funs [] funs = (trees,limit,group_captures) ∧
  lift_scope lift_runtime_rel (delete_all (funs.map Prod.fst) group_captures) bound ren
    (n,ds,used) source global locals ∧
  SUBSET (FDOM (fdomsub captures arg)) (FDOM group_captures) ∧
  arg ∈ exp_names_funs funs ∧ bump arg 0 ≤ n ∧
  (∀ name k, name ∈ funs'.map Prod.fst ∧ n ≤ k → name ≠ make_name k) ∧
  lift_runtime_rel value value' →
  lift_scope lift_runtime_rel captures (FUPDATE (bind_all (funs.map Prod.fst) bound) (arg,()))
    (fdomsub ren arg) (n,ds,used)
    {source with v := nsBind arg value (build_rec_env funs source source.v)} global
    ((arg,value') :: ((funs'.map Prod.fst).map (fun name => (name,Recclosure target funs' name)) ++ locals)) := by
  rintro ⟨hc,ha,hs,hu,hm,hb,hf,hv⟩
  exact lift_scope_bind ⟨lift_scope_domain_subset ⟨hu,lift_scope_rec_bindings ⟨hc,ha,hs,hf⟩⟩,hv,hb,
    fun x hx => lift_rec_certificate_argument_shadow ⟨hc,hm⟩ x hx.2⟩

/- HOL4: ∀funs name arg body. MEM (name,arg,body) funs ⇒
    exp_free_names body DELETE arg ⊆ exp_free_names_funs funs -/
theorem exp_free_names_funs_member : ∀ funs name arg body, (name,arg,body) ∈ funs →
  SUBSET (DIFF (exp_free_names body) (INSERT arg EMPTY)) (exp_free_names_funs funs) := by
  intro fs
  induction fs with
  | nil => simp
  | cons p fs ih =>
    rcases p with ⟨f,x,b⟩
    intro g y e h
    rw [exp_free_names_funs]
    rcases List.mem_cons.mp h with h|h
    · cases h
      intro z hz
      left
      simpa [DIFF,DELETE,INSERT,EMPTY] using hz
    · exact fun z hz => .inr (ih _ _ _ h z hz)

/- HOL4: lift_scope R captures bound ren (n,ds,used) source global locals ∧
  exp_free_names e ⊆ lift_renamed_names ren (FDOM captures) ∪ FDOM used ⇒
  ∀name. name ∈ exp_free_names e ⇒
    name ∈ FDOM used ∨ IS_SOME (ALOOKUP locals name) -/
theorem lift_scope_free_names_protected : lift_scope R captures bound ren (n,ds,used) source global locals ∧
  SUBSET (exp_free_names e) (UNION (lift_renamed_names ren (FDOM captures)) (FDOM used)) →
  ∀ name, exp_free_names e name → FDOM used name ∨ IS_SOME (ALOOKUP locals name) := by
  rintro ⟨hs,he⟩ y hy
  rcases he y hy with ⟨x,hx,hr⟩|hu
  · exact lift_scope_captures_protected hs x y ⟨hx,hr⟩
  · exact Or.inl hu

/- HOL4: lift_app_sim (:'ffi) clock D ⇒
  ∀source funs target funs' ren name name' arg body body' value value'
    (caller:'ffi evalSem$state).
    caller.clock ≤ clock + 1 ∧
    lift_rec_certificate lift_runtime_rel source funs target funs' ren ∧
    rename_var ren (Short name) = (Short name':(mlstring,mlstring) id) ∧
    find_recfun name funs = SOME (arg,body) ∧
    find_recfun name' funs' = SOME (arg,body') ∧ lift_runtime_rel value value' ⇒
    lift_body_refinement D caller
      (source with v := nsBind arg value (build_rec_env funs source source.v)) body
      (target with v := nsBind arg value' (build_rec_env funs' target target.v)) body' -/
theorem lift_rec_certificate_body_refinement {φ : Type} (clock : Nat) (D : DR) :
  lift_app_sim (φ := φ) (itself.the_value : itself φ) clock D →
  ∀ source funs target funs' ren name name' arg body body' value value' (caller : evalSem.state φ),
    caller.clock ≤ clock + 1 ∧ lift_rec_certificate lift_runtime_rel source funs target funs' ren ∧
    rename_var ren (Short name) = (Short name' : IdN) ∧ find_recfun name funs = some (arg,body) ∧
    find_recfun name' funs' = some (arg,body') ∧ lift_runtime_rel value value' →
    lift_body_refinement D caller
      {source with v := nsBind arg value (build_rec_env funs source source.v)} body
      {target with v := nsBind arg value' (build_rec_env funs' target target.v)} body' := by
  rintro app a fs t gs r p q x e d v w caller ⟨hk,hc,hr,hp,hq,hv⟩ s s' ⟨hl,hs⟩
  obtain ⟨i,d',hi,h1,h2,h3⟩ := lift_rec_certificate_find_recfun_index ⟨hc,hp,hr⟩
  rw [hq] at h3
  cases h3
  have hi' : i < LENGTH gs := by
    rw [LENGTH,← Aux.PartB_LIST_REL_length _ _ _ (lift_rec_certificate_function_names hc)]
    exact hi
  have hm : (p,x,e) ∈ fs := by rw [← h1,Aux.PartB_EL_eq _ _ hi]; exact List.getElem_mem _
  have hm' : (q,x,d) ∈ gs := by rw [← h2,Aux.PartB_EL_eq _ _ hi']; exact List.getElem_mem _
  have tr := lift_rec_certificate_body_scope_trace ⟨hc,hi⟩
  rw [h1,h2] at tr
  obtain ⟨b,base,tree,k,f,⟨n,ds,u⟩,⟨m,ys,z⟩,ini,last,fin,ls,ts,l,c,
    ha,hk',hx,hb,hf,_,_,hg,hg',hat,hsub,_,_,ht,htl,hlk,sc,ho,hn,hfresh⟩ := tr
  obtain ⟨_,hxmem,hsub'⟩ := exp_names_funs_member _ _ _ _ hm
  obtain ⟨ho',he⟩ := (Aux.PartB_EVERY_iff _ _).mp ho _ hm
  simp only at he ho' hb ha hsub hx
  rw [lift_scope_constructors sc,lift_global_decs_constructors _ _ _ hg] at he
  have sc' := lift_rec_certificate_bind_body_scope ⟨hc,hat,sc,hsub,hxmem,hx,hfresh,hv⟩
  obtain ⟨last',hfin,H⟩ := lift_exp_simulation clock D app e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ⟨ha,ho',he,hk',hf,hg,fun p q hp y hy h => hn p q
      ⟨Aux.M8PartA.ren_lookup (names := [x]) hp.1,hp.2⟩ (h.symm ▸ hsub' y hy),lift_function_body_routes hb⟩
  have eq := lift_global_decs_deterministic _ _ _ hfin _ hg'
  subst last'
  obtain ⟨sc'',G⟩ := H _ _ sc'
  have prot := lift_scope_free_names_protected ⟨sc'',
    (lift_annotated_state_properties ⟨ha,ho',hk',hf,lift_function_body_routes hb⟩).2.2.2⟩
  have eqc : t.c = last.c := (lift_rec_certificate_constructors hc).1.symm.trans
    ((lift_scope_constructors sc).trans ((lift_global_decs_constructors _ _ _ hg).trans
      (lift_global_decs_constructors _ _ _ hg').symm))
  refine G s s' _ ⟨by omega,hs,eqc,fun j hj => ?_⟩
  let bs := (gs.map Prod.fst).map (fun y => (y,Recclosure t gs y))
  refine Eq.trans ?_ (hlk ((x,w)::(bs ++ ls)) j (fun y hy => prot _ (hj y hy)))
  rw [Aux.M8PartA.rec_bindings]
  have hb' : MAP Prod.fst ((x,w)::bs) = x :: gs.map Prod.fst := by simp [bs,MAP,Function.comp_def]
  have hh := lift_bound_lookup (fvs := exp_free_names d) (globals := t.v)
    (globals' := nsBindList ls fin.v) ⟨hb',fun j h => htl j (fun y hy =>
      ⟨exp_free_names_funs_member _ _ _ _ hm' y ⟨(h y hy).1,fun hmem =>
        (h y hy).2 (List.mem_cons.mpr (.inl (hmem.elim id False.elim)))⟩,
        fun hmem => (h y hy).2 (List.mem_cons_of_mem _ hmem)⟩)⟩ j hj
  simpa only [bs,nsBindList,FOLDR,List.foldr_cons,List.foldr_append] using hh

/- HOL4: (∀pattern body. MEM (pattern,body) pes ⇒
    ∀(t:'ffi evalSem$state) t' source target.
      t.clock ≤ clock ∧ lift_state_rel lift_runtime_rel D t t' ∧
      lift_runtime_env lift_runtime_rel source target ⇒
      lift_eval_refinement lift_runtime_rel D (LIST_REL lift_runtime_rel)
        (evaluate t source [body]) (evaluate t' target [body])) ∧
  (s:'ffi evalSem$state).clock ≤ clock ∧
  lift_state_rel lift_runtime_rel D s s' ∧
  lift_runtime_env lift_runtime_rel env env' ∧
  lift_runtime_rel value value' ∧ lift_runtime_rel err err' ⇒
  lift_eval_refinement lift_runtime_rel D (LIST_REL lift_runtime_rel)
    (evaluate_match s env value pes err) (evaluate_match s' env' value' pes err') -/
theorem lift_evaluate_runtime_match_refinement {φ : Type} (clock : Nat) (D : DR)
    (s s' : evalSem.state φ) :
  (∀ pattern body, (pattern,body) ∈ pes → ∀ (t t' : evalSem.state φ) source target,
    t.clock ≤ clock ∧ lift_state_rel lift_runtime_rel D t t' ∧ lift_runtime_env lift_runtime_rel source target →
    lift_eval_refinement lift_runtime_rel D (LIST_REL lift_runtime_rel)
      (evaluate t source [body]) (evaluate t' target [body])) ∧
  s.clock ≤ clock ∧ lift_state_rel lift_runtime_rel D s s' ∧ lift_runtime_env lift_runtime_rel env env' ∧
  lift_runtime_rel value value' ∧ lift_runtime_rel err err' →
  lift_eval_refinement lift_runtime_rel D (LIST_REL lift_runtime_rel)
    (evaluate_match s env value pes err) (evaluate_match s' env' value' pes err') := by
  rintro ⟨h,hc,hs,he,hv,hr⟩
  have main := lift_evaluate_match_list_refinement (lift_closure_certificate lift_runtime_rel) (lift_runtime_env lift_runtime_rel)
    D s s' env env' pes pes value value' err err'
  rw [lift_runtime_rel_value_rel] at main
  apply main
  refine ⟨?_,he.1,hs,hv,hr⟩
  clear main
  induction pes with
  | nil => trivial
  | cons a ps ih =>
    obtain ⟨p,e⟩ := a
    refine ⟨⟨rfl,?_⟩,ih (fun p e hm => h _ _ (List.mem_cons_of_mem _ hm))⟩
    rintro t t' bs ds ⟨ht,_,hu,hb⟩
    exact h p e List.mem_cons_self _ _ _ _
      ⟨Nat.le_trans ht hc,hu,lift_runtime_env_bindings ⟨he,hb⟩⟩

/- HOL4: lift_app_sim (:'ffi) clock D ⇒
  ∀e (s:'ffi evalSem$state) s' env env'.
    s.clock ≤ clock ∧ lift_state_rel lift_runtime_rel D s s' ∧
    lift_runtime_env lift_runtime_rel env env' ⇒
    lift_eval_refinement lift_runtime_rel D (LIST_REL lift_runtime_rel)
      (evaluate s env [e]) (evaluate s' env' [e]) -/
theorem lift_evaluate_runtime_same_refinement {φ : Type} (clock : Nat) (D : DR) :
  lift_app_sim (φ := φ) (itself.the_value : itself φ) clock D →
  ∀ e (s s' : evalSem.state φ) env env', s.clock ≤ clock ∧
    lift_state_rel lift_runtime_rel D s s' ∧ lift_runtime_env lift_runtime_rel env env' →
    lift_eval_refinement lift_runtime_rel D (LIST_REL lift_runtime_rel)
      (evaluate s env [e]) (evaluate s' env' [e]) := by
  intro app e
  induction e using (_root_.measure (sizeOf : exp → Nat)).wf.induction with
  | h e ih =>
    change ∀ x : exp, sizeOf x < sizeOf e → _ at ih
    rintro s t a b ⟨hk,hs,he⟩
    have args : ∀ es : List exp, sizeOf es < sizeOf e →
        lift_eval_refinement lift_runtime_rel D (LIST_REL lift_runtime_rel)
          (evaluate s a (REVERSE es)) (evaluate t b (REVERSE es)) := by
      intro es hl
      refine lift_evaluate_list_refinement _ _ clock _ _ _ _ (Aux.M8PartA.rel_rev ?_) s t ⟨hk,hs⟩
      suffices ∀ xs : List exp, (∀ x, x ∈ xs → sizeOf x < sizeOf e) →
          LIST_REL (fun x y => ∀ (u v : state φ), u.clock ≤ clock ∧ lift_state_rel lift_runtime_rel D u v →
            lift_eval_refinement lift_runtime_rel D (LIST_REL lift_runtime_rel)
              (evaluate u a [x]) (evaluate v b [y])) xs xs from
        this es (fun x h => Nat.lt_trans (List.sizeOf_lt_of_mem h) hl)
      intro xs
      induction xs with
      | nil => intro; trivial
      | cons x xs recHyp =>
        intro hm
        exact ⟨fun u v h => ih x (hm x List.mem_cons_self) _ _ _ _ ⟨h.1,h.2,he⟩,
          recHyp (fun y h => hm y (List.mem_cons_of_mem _ h))⟩
    cases e with
    | Lit l =>
      rw [evaluate,evaluate]
      exact .inr ⟨hs,lift_runtime_rel_refl,trivial⟩
    | Ident i =>
      have hr := he.2.2 i
      rw [evaluate,evaluate]
      cases ha : nsLookup a.v i <;> cases hb : nsLookup b.v i <;> rw [ha,hb] at hr
      · exact .inl rfl
      · cases hr
      · cases hr
      · exact .inr ⟨hs,hr,trivial⟩
    | Fun x e =>
      rw [evaluate,evaluate]
      exact .inr ⟨hs,lift_closure_certificate_runtime_rel
        (.inr (.inl ⟨_,_,_,_,rfl,rfl,he⟩)),trivial⟩
    | App o es => exact app _ _ _ _ _ _ _ ⟨hk,hs,args es (by simp; omega)⟩
    | Con cn es =>
      have h := lift_evaluate_con_refinement (lift_closure_certificate lift_runtime_rel)
        (lift_runtime_env lift_runtime_rel) D s t a b es es cn
      rw [lift_runtime_rel_value_rel] at h
      exact h ⟨he.1,rfl,hs,args es (by simp; omega)⟩
    | Raise x => exact lift_evaluate_raise_refinement (ih x (by simp) s t a b ⟨hk,hs,he⟩)
    | Tannot x _ | Lannot x _ =>
      rw [evaluate,evaluate]
      exact ih x (by simp; omega) s t a b ⟨hk,hs,he⟩
    | Open path x =>
      have hr := lift_runtime_env_open (path := path) he
      rw [evaluate,evaluate]
      cases ha : open_dec_env path a <;> cases hb : open_dec_env path b <;> rw [ha,hb] at hr
      · exact .inl rfl
      · cases hr
      · cases hr
      · exact ih x (by simp; omega) s t _ _ ⟨hk,hs,lift_runtime_env_extend ⟨he,hr⟩⟩
    | Letrec fs x =>
      rw [evaluate,evaluate]
      split
      · exact ih x (by simp; omega) s t _ _ ⟨hk,hs,lift_runtime_env_build_rec_env he⟩
      · exact .inl rfl
    | Let name x y =>
      refine lift_evaluate_let_refinement _ _ _ _ _ _ _ _ _ _ _ _
        ⟨ih x (by simp; omega) s t a b ⟨hk,hs,he⟩,?_⟩
      rintro u v i j ⟨hl,hr,hv⟩
      refine ih y (by simp; omega) u v _ _ ⟨Nat.le_trans hl hk,hr,?_⟩
      cases name with
      | none => exact he
      | some n => exact lift_runtime_env_bind ⟨he,hv⟩
    | Log o x y =>
      have h := lift_evaluate_log_refinement (lift_closure_certificate lift_runtime_rel)
        (lift_runtime_env lift_runtime_rel) D s t a b o x x y y
      rw [lift_runtime_rel_value_rel] at h
      exact h ⟨ih x (by simp; omega) s t a b ⟨hk,hs,he⟩,
        fun u v hr => ih y (by simp; omega) u v a b ⟨Nat.le_trans hr.1 hk,hr.2,he⟩⟩
    | If x y z =>
      have h := lift_evaluate_if_refinement (lift_closure_certificate lift_runtime_rel)
        (lift_runtime_env lift_runtime_rel) D s t a b x x y y z z
      rw [lift_runtime_rel_value_rel] at h
      exact h ⟨ih x (by simp; omega) s t a b ⟨hk,hs,he⟩,
        fun u v hr => ih y (by simp; omega) u v a b ⟨Nat.le_trans hr.1 hk,hr.2,he⟩,
        fun u v hr => ih z (by simp; omega) u v a b ⟨Nat.le_trans hr.1 hk,hr.2,he⟩⟩
    | Handle x ps | Mat x ps =>
      have h := lift_evaluate_handle_refinement (lift_closure_certificate lift_runtime_rel)
        (lift_runtime_env lift_runtime_rel) D s t a b x x ps ps
      have m := lift_evaluate_mat_refinement (lift_closure_certificate lift_runtime_rel)
        (lift_runtime_env lift_runtime_rel) D s t a b x x ps ps
      rw [lift_runtime_rel_value_rel] at h m
      first | apply h | apply m
      refine ⟨he.1,rfl,ih x (by simp; omega) s t a b ⟨hk,hs,he⟩,?_⟩
      rintro u v i j ⟨hl,hr,hv⟩
      refine lift_evaluate_runtime_match_refinement clock D u v
        ⟨fun p y hm => ih y ?_,Nat.le_trans hl hk,hr,he,hv,?_⟩
      · have := List.sizeOf_lt_of_mem hm
        simp at this ⊢; omega
      · first | exact hv | exact lift_runtime_rel_refl
    | Assert x sa =>
      obtain ⟨u,r,v,q,ha,hb,_,h⟩ := lift_eval_refinement_single (ih x (by simp; omega) s t a b ⟨hk,hs,he⟩)
      rw [evaluate,evaluate,ha,hb]
      rcases h with rfl|⟨hr,⟨i,j,rfl,rfl,hv⟩|⟨i,j,rfl,rfl,hv⟩|⟨i,rfl,rfl⟩⟩
      · exact .inl rfl
      · dsimp only [HD]
        split
        · rename_i hc
          have h := (lift_value_rel_check_shape (lift_closure_certificate lift_runtime_rel)
            (lift_runtime_env lift_runtime_rel)).1
          rw [lift_runtime_rel_value_rel] at h
          rw [← he.1,if_pos (h _ _ _ _ ⟨hv,hc⟩)]
          exact .inr ⟨hr,hv,trivial⟩
        · exact .inl rfl
      · exact .inr ⟨hr,hv⟩
      · exact .inr ⟨hr,rfl⟩

/- HOL4: env.c = env'.c ∧
  (check_exp_constructors env.c body ⇒ check_exp_constructors env'.c body') ∧
  lift_eval_refinement lift_runtime_rel D (LIST_REL lift_runtime_rel)
    (evaluate (s:'ffi evalSem$state) env [body])
    (evaluate s' env' [body']) ⇒
  lift_eval_refinement lift_runtime_rel D (lift_runtime_env lift_runtime_rel)
    (evaluate_decs s env [Dlet locs pattern body])
    (evaluate_decs s' env' [Dlet locs pattern body']) -/
theorem lift_evaluate_dlet_refinement {φ : Type} (s s' : evalSem.state φ) (env env' : sem_env v) (locs : ast.locs) :
  env.c = env'.c ∧ (check_exp_constructors env.c body → check_exp_constructors env'.c body') ∧
  lift_eval_refinement lift_runtime_rel D (LIST_REL lift_runtime_rel)
    (evaluate s env [body]) (evaluate s' env' [body']) →
  lift_eval_refinement lift_runtime_rel D (lift_runtime_env lift_runtime_rel)
    (evaluate_decs s env [Dlet locs pattern body]) (evaluate_decs s' env' [Dlet locs pattern body']) := by
  rintro ⟨hc,hk,h⟩
  rw [evaluate_decs,evaluate_decs]
  split
  · rename_i hp
    rw [if_pos ⟨hp.1,hk hp.2⟩]
    obtain ⟨t,r,u,q,ha,hb,_,hh⟩ := lift_eval_refinement_single h
    rw [ha,hb]
    rcases hh with rfl|⟨hs,⟨x,y,rfl,rfl,hr⟩|⟨x,y,rfl,rfl,hr⟩|⟨a,rfl,rfl⟩⟩
    · exact .inl rfl
    · have hm := lift_value_rel_pmatch.1 env.c t.refs u.refs pattern x y [] [] (lift_closure_certificate lift_runtime_rel) (lift_runtime_env lift_runtime_rel)
      rw [lift_runtime_rel_value_rel] at hm
      specialize hm ⟨hr,True.intro,fun n => LIST_REL_OPTREL_store_lookup _ _ _ n hs.2.2.2.2.2.2⟩
      dsimp only [HD]
      rw [← hc]
      generalize pmatch env.c t.refs pattern x [] = a at *
      generalize pmatch env.c u.refs pattern y [] = b at *
      cases a <;> cases b <;> simp only [lift_match_rel] at hm <;> try contradiction
      all_goals try solve | exact .inl rfl
      all_goals try solve | exact .inr ⟨hs,lift_runtime_rel_refl⟩
      have he : lift_runtime_env lift_runtime_rel {v := nsEmpty,c := nsEmpty} {v := nsEmpty,c := nsEmpty} :=
        lift_runtime_env_refl
      have hd := lift_runtime_env_bindings ⟨he,hm⟩
      simp only [(namespaceProps.nsAppend_nsEmpty _).1] at hd
      exact .inr ⟨hs,hd⟩
    · exact .inr ⟨hs,hr⟩
    · exact .inr ⟨hs,rfl⟩
  · exact .inl rfl

/- HOL4: lift_eval_refinement lift_runtime_rel D (lift_runtime_env lift_runtime_rel)
    (evaluate_decs (s:'ffi evalSem$state) env ds)
    (evaluate_decs s' env' ds') ⇒
  lift_eval_refinement lift_runtime_rel D (lift_runtime_env lift_runtime_rel)
    (evaluate_decs s env [Dmod name ds]) (evaluate_decs s' env' [Dmod name ds']) -/
theorem lift_evaluate_dmod_refinement : lift_eval_refinement lift_runtime_rel D (lift_runtime_env lift_runtime_rel)
    (evaluate_decs s env ds) (evaluate_decs s' env' ds') →
  lift_eval_refinement lift_runtime_rel D (lift_runtime_env lift_runtime_rel)
    (evaluate_decs s env [Dmod name ds]) (evaluate_decs s' env' [Dmod name ds']) := by
  intro h
  rw [evaluate_decs,evaluate_decs]
  generalize evaluate_decs s env ds = a at *
  generalize evaluate_decs s' env' ds' = b at *
  obtain ⟨t,r⟩ := a
  obtain ⟨u,q⟩ := b
  rcases h with h|⟨hs,hr⟩
  · change r = _ at h
    subst r
    exact .inl rfl
  change lift_result_rel _ _ r q at hr
  rcases lift_result_rel_cases.mp hr with ⟨x,y,rfl,rfl,h⟩|⟨x,y,rfl,rfl,h⟩|⟨x,rfl,rfl⟩
  · refine .inr ⟨hs,?_⟩
    rw [lift_runtime_env_namespace] at h
    exact lift_runtime_env_namespace.mpr ⟨congrArg (nsLift name) h.1,
      (namespaceProps.nsAll2_nsLift _ _ _ _).mpr h.2⟩
  · exact .inr ⟨hs,h⟩
  · exact .inr ⟨hs,rfl⟩

/- HOL4: lift_runtime_env lift_runtime_rel env env' ∧
  lift_eval_refinement lift_runtime_rel D (lift_runtime_env lift_runtime_rel)
    (evaluate_decs (s:'ffi evalSem$state) env ds1)
    (evaluate_decs s' env' ds1') ∧
  (∀t delta (t':'ffi evalSem$state) e'.
    evaluate_decs s env ds1 = (t,Rval delta) ∧
    t.clock ≤ s.clock ∧ lift_state_rel lift_runtime_rel D t t' ∧
    lift_runtime_env lift_runtime_rel (delta +++ env) e' ⇒
    lift_eval_refinement lift_runtime_rel D (lift_runtime_env lift_runtime_rel)
      (evaluate_decs t (delta +++ env) ds2) (evaluate_decs t' e' ds2')) ⇒
  lift_eval_refinement lift_runtime_rel D (lift_runtime_env lift_runtime_rel)
    (evaluate_decs s env [Dlocal ds1 ds2]) (evaluate_decs s' env' [Dlocal ds1' ds2']) -/
theorem lift_evaluate_dlocal_refinement : lift_runtime_env lift_runtime_rel env env' ∧
  lift_eval_refinement lift_runtime_rel D (lift_runtime_env lift_runtime_rel)
    (evaluate_decs s env ds1) (evaluate_decs s' env' ds1') ∧
  (∀ t delta t' e',
    evaluate_decs s env ds1 = (t,Rval delta) ∧
    t.clock ≤ s.clock ∧ lift_state_rel lift_runtime_rel D t t' ∧
    lift_runtime_env lift_runtime_rel (extend_dec_env delta env) e' →
    lift_eval_refinement lift_runtime_rel D (lift_runtime_env lift_runtime_rel)
      (evaluate_decs t (extend_dec_env delta env) ds2) (evaluate_decs t' e' ds2')) →
  lift_eval_refinement lift_runtime_rel D (lift_runtime_env lift_runtime_rel)
    (evaluate_decs s env [Dlocal ds1 ds2]) (evaluate_decs s' env' [Dlocal ds1' ds2']) := by
  rintro ⟨hen,h,hk⟩
  haveI : Nonempty _ := ⟨s.ffi.ffi_state⟩
  rw [evaluate_decs,evaluate_decs,(evalSem.fix_clock_evaluate s env [] ds1).2,
      (evalSem.fix_clock_evaluate s' env' [] ds1').2]
  generalize ha : evaluate_decs s env ds1 = a at *
  generalize hb : evaluate_decs s' env' ds1' = b at *
  obtain ⟨t,r⟩ := a
  obtain ⟨u,q⟩ := b
  rcases h with h|⟨hs,hr⟩
  · change r = _ at h
    subst r
    exact .inl rfl
  change lift_result_rel _ _ r q at hr
  rcases lift_result_rel_cases.mp hr with ⟨x,y,rfl,rfl,h⟩|⟨x,y,rfl,rfl,h⟩|⟨x,rfl,rfl⟩
  · have ht := hk _ _ _ _ ⟨rfl,evalSem.evaluate_clock.2.2 _ _ _ _ _ ha,hs,lift_runtime_env_extend ⟨hen,h⟩⟩
    exact ht
  · exact .inr ⟨hs,h⟩
  · exact .inr ⟨hs,rfl⟩

/- HOL4: lift_runtime_env lift_runtime_rel env env' ∧
  lift_eval_refinement lift_runtime_rel D (lift_runtime_env lift_runtime_rel)
    (evaluate_decs (s:'ffi evalSem$state) env [d])
    (evaluate_decs s' env' [d']) ∧
  (∀t delta (t':'ffi evalSem$state) e'.
    evaluate_decs s env [d] = (t,Rval delta) ∧
    t.clock ≤ s.clock ∧ lift_state_rel lift_runtime_rel D t t' ∧
    lift_runtime_env lift_runtime_rel (delta +++ env) e' ⇒
    lift_eval_refinement lift_runtime_rel D (lift_runtime_env lift_runtime_rel)
      (evaluate_decs t (delta +++ env) ds) (evaluate_decs t' e' ds')) ⇒
  lift_eval_refinement lift_runtime_rel D (lift_runtime_env lift_runtime_rel)
    (evaluate_decs s env (d::ds)) (evaluate_decs s' env' (d'::ds')) -/
theorem lift_evaluate_decs_cons_refinement : lift_runtime_env lift_runtime_rel env env' ∧
  lift_eval_refinement lift_runtime_rel D (lift_runtime_env lift_runtime_rel)
    (evaluate_decs s env [d]) (evaluate_decs s' env' [d']) ∧
  (∀ t delta t' e',
    evaluate_decs s env [d] = (t,Rval delta) ∧
    t.clock ≤ s.clock ∧ lift_state_rel lift_runtime_rel D t t' ∧
    lift_runtime_env lift_runtime_rel (extend_dec_env delta env) e' →
    lift_eval_refinement lift_runtime_rel D (lift_runtime_env lift_runtime_rel)
      (evaluate_decs t (extend_dec_env delta env) ds) (evaluate_decs t' e' ds')) →
  lift_eval_refinement lift_runtime_rel D (lift_runtime_env lift_runtime_rel)
    (evaluate_decs s env (d::ds)) (evaluate_decs s' env' (d'::ds')) := by
  rintro ⟨hen,h,hk⟩
  haveI : Nonempty _ := ⟨s.ffi.ffi_state⟩
  rw [evalSemProps.evaluate_decs_cons s env d ds,evalSemProps.evaluate_decs_cons s' env' d' ds']
  generalize ha : evaluate_decs s env [d] = a at *
  generalize hb : evaluate_decs s' env' [d'] = b at *
  obtain ⟨t,r⟩ := a
  obtain ⟨u,q⟩ := b
  rcases h with h|⟨hs,hr⟩
  · change r = _ at h
    subst r
    exact .inl rfl
  change lift_result_rel _ _ r q at hr
  rcases lift_result_rel_cases.mp hr with ⟨x,y,rfl,rfl,h⟩|⟨x,y,rfl,rfl,h⟩|⟨x,rfl,rfl⟩
  · have ht := hk _ _ _ _ ⟨rfl,evalSem.evaluate_clock.2.2 _ _ _ _ _ ha,hs,lift_runtime_env_extend ⟨hen,h⟩⟩
    dsimp only
    generalize evaluate_decs t (extend_dec_env x env) ds = a at *
    generalize evaluate_decs u (extend_dec_env y env') ds' = b at *
    obtain ⟨t',r'⟩ := a
    obtain ⟨u',q'⟩ := b
    rcases ht with he|⟨hs',hr'⟩
    · change r' = _ at he
      subst r'
      exact .inl rfl
    change lift_result_rel _ _ r' q' at hr'
    rcases lift_result_rel_cases.mp hr' with ⟨z,w,rfl,rfl,hz⟩|⟨z,w,rfl,rfl,hz⟩|⟨z,rfl,rfl⟩
    · exact .inr ⟨hs',lift_runtime_env_extend ⟨h,hz⟩⟩
    · exact .inr ⟨hs',hz⟩
    · exact .inr ⟨hs',rfl⟩
  · exact .inr ⟨hs,h⟩
  · exact .inr ⟨hs,rfl⟩

/- HOL4: lift_declare_env_rel D ∧ lift_state_rel lift_runtime_rel D s s' ∧
  lift_runtime_env lift_runtime_rel env env' ⇒
  lift_eval_refinement lift_runtime_rel D (lift_runtime_env lift_runtime_rel)
    (evaluate_decs (s:'ffi evalSem$state) env [Denv name])
    (evaluate_decs s' env' [Denv name]) -/
theorem lift_evaluate_denv_refinement : lift_declare_env_rel D ∧ lift_state_rel lift_runtime_rel D s s' ∧
  lift_runtime_env lift_runtime_rel env env' →
  lift_eval_refinement lift_runtime_rel D (lift_runtime_env lift_runtime_rel)
    (evaluate_decs s env [Denv name]) (evaluate_decs s' env' [Denv name]) := by
  rintro ⟨hd,hs,he⟩
  have hr := hd _ _ _ _ ⟨hs.2.2.2.2.2.1,he⟩
  rw [evaluate_decs,evaluate_decs]
  generalize evalSem.declare_env s.eval_state env = a at *
  generalize evalSem.declare_env s'.eval_state env' = b at *
  rcases a with _|⟨x,u⟩ <;> rcases b with _|⟨y,w⟩ <;>
    simp only [OPTREL] at hr <;> try contradiction
  · exact .inl rfl
  · obtain ⟨hc,hf,ho,hn,hx,_,hl⟩ := hs
    have hem : lift_runtime_env lift_runtime_rel {v := nsEmpty,c := nsEmpty} {v := nsEmpty,c := nsEmpty} :=
      lift_runtime_env_refl
    exact .inr ⟨⟨hc,hf,ho,hn,hx,hr.2,hl⟩,lift_runtime_env_bind (name := name) ⟨hem,hr.1⟩⟩

/- HOL4: lift_state_rel lift_runtime_rel D s s' ∧ lift_runtime_env lift_runtime_rel env env' ⇒
  lift_eval_refinement lift_runtime_rel D (lift_runtime_env lift_runtime_rel)
    (evaluate_decs (s:'ffi evalSem$state) env [Dopen locs path])
    (evaluate_decs s' env' [Dopen locs path]) -/
theorem lift_evaluate_dopen_refinement (locs : ast.locs) : lift_state_rel lift_runtime_rel D s s' ∧
  lift_runtime_env lift_runtime_rel env env' →
  lift_eval_refinement lift_runtime_rel D (lift_runtime_env lift_runtime_rel)
    (evaluate_decs s env [Dopen locs path]) (evaluate_decs s' env' [Dopen locs path]) := by
  rintro ⟨hs,h⟩
  have hr := lift_runtime_env_open (path := path) h
  rw [evaluate_decs,evaluate_decs]
  cases ha : open_dec_env path env <;> cases hb : open_dec_env path env' <;>
    rw [ha,hb] at hr
  · exact .inl rfl
  · cases hr
  · cases hr
  · exact .inr ⟨hs,hr⟩

theorem _root_.Aux.M8PartA.rec_delta (a b : EnvV) (fs gs : Funs)
    (hn : fs.map Prod.fst = gs.map Prod.fst)
    (hr : ∀ x, x ∈ fs.map Prod.fst → lift_runtime_rel (Recclosure a fs x) (Recclosure b gs x)) :
    lift_runtime_env lift_runtime_rel {v := build_rec_env fs a nsEmpty,c := nsEmpty}
      {v := build_rec_env gs b nsEmpty,c := nsEmpty} := by
  rw [Aux.M8PartA.rec_bindings,Aux.M8PartA.rec_bindings,← hn]
  generalize fs.map Prod.fst = xs at hr ⊢
  induction xs with
  | nil => exact lift_runtime_env_refl
  | cons x xs ih =>
    exact lift_runtime_env_bind (name := x)
      ⟨ih (fun y h => hr y (List.mem_cons_of_mem _ h)),hr x List.mem_cons_self⟩

/- HOL4: (∀e (s:'ffi evalSem$state) s' env env'.
    s.clock ≤ clock ∧ lift_state_rel lift_runtime_rel D s s' ∧
    lift_runtime_env lift_runtime_rel env env' ⇒
    lift_eval_refinement lift_runtime_rel D (LIST_REL lift_runtime_rel)
      (evaluate s env [e]) (evaluate s' env' [e])) ∧
  lift_declare_env_rel D ⇒
  ∀(s:'ffi evalSem$state) env ds s' env'.
    s.clock ≤ clock ∧ lift_state_rel lift_runtime_rel D s s' ∧
    lift_runtime_env lift_runtime_rel env env' ⇒
    lift_eval_refinement lift_runtime_rel D (lift_runtime_env lift_runtime_rel)
      (evaluate_decs s env ds) (evaluate_decs s' env' ds) -/
theorem lift_evaluate_decs_runtime_same_refinement {φ : Type} (clock : Nat) (D : DR) :
  (∀ (e : exp) (s s' : evalSem.state φ) env env', s.clock ≤ clock ∧
    lift_state_rel lift_runtime_rel D s s' ∧ lift_runtime_env lift_runtime_rel env env' →
    lift_eval_refinement lift_runtime_rel D (LIST_REL lift_runtime_rel)
      (evaluate s env [e]) (evaluate s' env' [e])) ∧ lift_declare_env_rel D →
  ∀ (s s' : evalSem.state φ) env env' ds, s.clock ≤ clock ∧ lift_state_rel lift_runtime_rel D s s' ∧
    lift_runtime_env lift_runtime_rel env env' →
    lift_eval_refinement lift_runtime_rel D (lift_runtime_env lift_runtime_rel)
      (evaluate_decs s env ds) (evaluate_decs s' env' ds) := by
  rintro ⟨expr,decl⟩ s t a b ds
  induction ds using (_root_.measure (sizeOf : List dec → Nat)).wf.induction generalizing s t a b with
  | h ds ih =>
    change ∀ xs : List dec, sizeOf xs < sizeOf ds → _ at ih
    rintro ⟨hk,hs,he⟩
    cases ds with
    | nil =>
      rw [evaluate_decs,evaluate_decs]
      exact .inr ⟨hs,lift_runtime_env_refl⟩
    | cons d ds =>
      refine lift_evaluate_decs_cons_refinement ⟨he,?_,fun u _ v c h =>
        ih ds (by simp; omega) _ _ _ _ ⟨Nat.le_trans h.2.1 hk,h.2.2⟩⟩
      cases d with
      | Dlet l p e =>
        exact lift_evaluate_dlet_refinement _ _ _ _ _ ⟨he.1,by rw [he.1]; exact id,expr _ _ _ _ _ ⟨hk,hs,he⟩⟩
      | Dmod m xs => exact lift_evaluate_dmod_refinement (ih xs (by simp; omega) _ _ _ _ ⟨hk,hs,he⟩)
      | Dlocal xs ys =>
        exact lift_evaluate_dlocal_refinement ⟨he,ih xs (by simp; omega) _ _ _ _ ⟨hk,hs,he⟩,
          fun u _ v c h => ih ys (by simp; omega) _ _ _ _ ⟨Nat.le_trans h.2.1 hk,h.2.2⟩⟩
      | Denv n => exact lift_evaluate_denv_refinement ⟨decl,hs,he⟩
      | Dopen l p => exact lift_evaluate_dopen_refinement _ ⟨hs,he⟩
      | Dletrec l fs =>
        rw [evaluate_decs,evaluate_decs,he.1]
        split
        · exact .inr ⟨hs,Aux.M8PartA.rec_delta a b fs fs rfl
            (fun x _ => (lift_runtime_rel_cases_l.2.2.2.2.2.1 _ _ _ _).mpr
              ⟨_,_,_,rfl,.inr (.inr (.inr ⟨_,_,_,_,rfl,rfl,he⟩))⟩)⟩
        · exact .inl rfl
      | Dtabbrev =>
        rw [evaluate_decs,evaluate_decs]
        exact .inr ⟨hs,lift_runtime_env_refl⟩
      | Dtype =>
        rw [evaluate_decs,evaluate_decs]
        split
        · obtain ⟨hc,hf,ho,hn,hx,hd,hl⟩ := hs
          rw [hn]
          exact .inr ⟨⟨hc,hf,ho,rfl,hx,hd,hl⟩,lift_runtime_env_refl⟩
        · exact .inl rfl
      | Dexn =>
        rw [evaluate_decs,evaluate_decs]
        obtain ⟨hc,hf,ho,hn,hx,hd,hl⟩ := hs
        rw [hx]
        exact .inr ⟨⟨hc,hf,ho,hn,rfl,hd,hl⟩,lift_runtime_env_refl⟩

/- HOL4: (∀value value'. success_rel value value' ⇒ success_rel' value value') ∧
  lift_eval_refinement R D success_rel
    (source_eval:'ffi evalSem$state # ('a,v) result) target_eval ⇒
  lift_eval_refinement R D success_rel' source_eval target_eval -/
theorem lift_eval_refinement_mono :
  (∀ value value', success_rel value value' → success_rel' value value') ∧
  lift_eval_refinement R D success_rel source_eval target_eval →
  lift_eval_refinement R D success_rel' source_eval target_eval := by
  rcases source_eval with ⟨source_state, source_result⟩
  rcases target_eval with ⟨target_state, target_result⟩
  rintro ⟨hm, hrel⟩
  rcases hrel with hbad | ⟨hs, hr⟩
  · exact Or.inl hbad
  · apply Or.inr
    refine ⟨hs, ?_⟩
    have hrr : lift_result_rel success_rel' R source_result target_result := by
      cases source_result with
      | Rval a =>
          cases target_result with
          | Rval b => exact hm a b hr
          | Rerr e => simp [lift_result_rel] at hr ⊢
      | Rerr e =>
          cases target_result with
          | Rval b => simp [lift_result_rel] at hr ⊢
          | Rerr e' => cases e <;> cases e' <;>
              simp [lift_result_rel] at hr ⊢ <;> assumption
    exact hrr

/- HOL4: lift_app_sim (:'ffi) clock D ⇒
  ∀locs pattern body source target (s:'ffi evalSem$state) s'.
    s.clock ≤ clock ∧ lift_state_rel lift_runtime_rel D s s' ∧
    lift_runtime_env lift_runtime_rel source target ⇒
    lift_eval_refinement lift_runtime_rel D (lift_runtime_env lift_runtime_rel)
      (evaluate_decs s source [Dlet locs pattern body])
      (evaluate_decs s' target [compile_dec (Dlet locs pattern body)]) -/
theorem compile_dlet_refinement {φ : Type} (clock : Nat) (D : DR) :
  lift_app_sim (φ := φ) (itself.the_value : itself φ) clock D →
  ∀ locs pattern body source target (s s' : evalSem.state φ), s.clock ≤ clock ∧
    lift_state_rel lift_runtime_rel D s s' ∧ lift_runtime_env lift_runtime_rel source target →
    lift_eval_refinement lift_runtime_rel D (lift_runtime_env lift_runtime_rel)
      (evaluate_decs s source [Dlet locs pattern body])
      (evaluate_decs s' target [compile_dec (Dlet locs pattern body)]) := by
  rintro app l p e a b s t ⟨hk,hs,he⟩
  rw [compile_dec]
  by_cases ho : source_dce.no_Open e
  · rw [if_neg (not_not.mpr ho)]
    by_cases hc : check_exp_constructors a.c e
    · obtain ⟨tree,n,f,ha⟩ : ∃ tree n f, annotate_exp [] e = (tree,n,f) := ⟨_,_,_,rfl⟩
      obtain ⟨d,m,ys,w,hl⟩ : ∃ d m ys w, lower_exp KeepValue str_empty FEMPTY
          (bump_pat n p,[],bind_all (pat_bindings p) f) tree = (d,m,ys,w) := ⟨_,_,_,_,rfl⟩
      obtain ⟨last,hg,H⟩ := lower_let_simulation clock D app _ _ _ _ _ _ _ _ _ _ _ ⟨ha,ho,hc,he,hl⟩
      simp only [ha,hl]
      rw [make_local_evaluates (lift_global_decs_evaluates _ _ _ hg t)]
      have eq := he.1.trans (lift_global_decs_constructors _ _ _ hg).symm
      exact lift_evaluate_dlet_refinement _ _ _ _ _ ⟨eq,fun _ =>
        lift_exp_constructors.2.1 _ _ _ _ _ _ _ _
          ⟨hl,annotate_constructors.1 _ _ _ _ _ _ ⟨ha,eq ▸ hc⟩⟩,H s t ⟨hk,hs⟩⟩
    · left
      rw [evaluate_decs,if_neg (fun h => hc h.2)]
  · rw [if_pos ho]
    exact lift_evaluate_dlet_refinement _ _ _ _ _ ⟨he.1,by rw [he.1]; exact id,
      lift_evaluate_runtime_same_refinement clock D app _ _ _ _ _ ⟨hk,hs,he⟩⟩

/- HOL4: lift_app_sim (:'ffi) clock D ⇒
  ∀funs trees n captures compiled out_n ds used source target.
    annotate_funs [] funs = (trees,n,captures) ∧
    EVERY (λ(f,x,e). source_dce$no_Open e ∧ check_exp_constructors source.c e) funs ∧
    ALL_DISTINCT (MAP FST funs) ∧ lift_runtime_env lift_runtime_rel source target ∧
    lift_funs (bind_all (MAP FST funs) str_empty) FEMPTY
      [HOL4 proof text removed]
      (MAP (λ(f,x,e). (f,x)) funs) trees = (compiled,out_n,ds,used) ⇒
    ∃final.
      lift_global_decs (REVERSE ds) target final ∧
      lift_rec_certificate lift_runtime_rel source funs final compiled FEMPTY -/
theorem lower_letrec_certificate {φ : Type} (clock : Nat) (D : DR) :
  lift_app_sim (φ := φ) (itself.the_value : itself φ) clock D →
  ∀ funs trees n captures compiled out_n ds used source target,
    annotate_funs [] funs = (trees,n,captures) ∧
    EVERY (fun z => source_dce.no_Open z.2.2 ∧ check_exp_constructors source.c z.2.2) funs ∧
    ALL_DISTINCT (funs.map Prod.fst) ∧ lift_runtime_env lift_runtime_rel source target ∧
    lift_funs (bind_all (funs.map Prod.fst) FEMPTY) FEMPTY
      (n,[],bind_all (funs.map Prod.fst) captures) (funs.map (fun x => (x.1,x.2.1))) trees =
      (compiled,out_n,ds,used) → ∃ final,
      lift_global_decs (REVERSE ds) target final ∧
      lift_rec_certificate lift_runtime_rel source funs final compiled FEMPTY := by
  rintro app fs ts n f gs m ys w a b ⟨ha,ho,hd,he,hl⟩
  have hno : EVERY (fun z => source_dce.no_Open z.2.2) fs := Aux.M8PartA.every_mono (fun _ h => h.1) ho
  have hf := initial_letrec_state_fresh ⟨ha,hno⟩
  obtain ⟨last,hg⟩ := lift_funs_global_decs clock D fs ts n f (fs.map (fun x => (x.1,x.2.1)))
    _ FEMPTY n [] _ gs m ys w b b ⟨fun _ _ e _ => lift_exp_simulation clock D app e,ha,
      by simp [Function.comp_def],by rw [← he.1]; exact ho,Nat.le_refl _,hf,.nil,
      by simp [FLOOKUP,FEMPTY],hl⟩
  have hn : gs.map Prod.fst = fs.map Prod.fst := by
    have hh := lift_funs_names_prefix hl
    rw [annotate_LENGTH.2.2 _ _ _ _ _ ha] at hh
    simp [MAP,TAKE,LENGTH,Function.comp_def] at hh
    exact hh.trans (List.take_of_length_le (by simp))
  have hz : List.zip (fs.map Prod.fst) (fs.map (fun x => x.2.1)) = fs.map (fun x => (x.1,x.2.1)) := by
    suffices ∀ xs : Funs, List.zip (xs.map Prod.fst) (xs.map (fun x => x.2.1)) = xs.map (fun x => (x.1,x.2.1)) from this fs
    intro xs; induction xs <;> simp_all only [List.map_cons,List.map_nil,List.zip_cons_cons,List.zip_nil_left]
  have sc := initial_letrec_scope ⟨ha,he⟩
  refine ⟨last,hg,?_⟩
  apply lift_scope_rec_certificate (locals := []) (bound := FEMPTY) (initial := b)
    (base := b) (ds := []) (used := bind_all (fs.map Prod.fst) f) (n := n)
  refine ⟨ha,ho,hd,hn.symm ▸ hd,?_,Nat.le_refl _,hf,?_,.nil,hg,?_,?_,?_,by simp [FLOOKUP,FEMPTY]⟩
  · rw [hn]
    generalize fs.map Prod.fst = xs
    induction xs with
    | nil => trivial
    | cons x xs ih => exact ⟨rename_var_empty,ih⟩
  · rw [hn,hz]; exact hl
  · exact lift_scope_domain_subset ⟨fun _ h => (Aux.M8PartA.dom_delete.mp h).1,sc⟩
  · rintro x y ⟨_,hr⟩
    rw [rename_var_empty] at hr
    cases hr
    rw [hn]
  · rw [hn]
    rintro x k ⟨hx,hk⟩
    exact Ne.symm (bump_make_name (Nat.le_trans (annotate_all_name_bound.2.2.2 _ _ _ _ _ _
      ⟨ha,hno,recursive_names_all_names _ _ hx⟩) hk))

/- HOL4: lift_state_rel lift_runtime_rel D (s:'ffi evalSem$state) s' ∧
  lift_rec_certificate lift_runtime_rel source funs target funs' FEMPTY ⇒
  lift_eval_refinement lift_runtime_rel D (lift_runtime_env lift_runtime_rel)
    (evaluate_decs s source [Dletrec locs funs])
    (evaluate_decs s' target [Dletrec locs funs']) -/
theorem lift_evaluate_dletrec_refinement (locs : ast.locs) : lift_state_rel lift_runtime_rel D s s' ∧
  lift_rec_certificate lift_runtime_rel source funs target funs' FEMPTY →
  lift_eval_refinement lift_runtime_rel D (lift_runtime_env lift_runtime_rel)
    (evaluate_decs s source [Dletrec locs funs]) (evaluate_decs s' target [Dletrec locs funs']) := by
  rintro ⟨hs,h⟩
  have hc := lift_rec_certificate_constructors h
  have hh := h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hd,hd',hr,_⟩ := hh
  have hn : funs.map Prod.fst = funs'.map Prod.fst := by
    revert hr
    generalize funs.map Prod.fst = xs
    generalize funs'.map Prod.fst = ys
    intro hr
    induction xs generalizing ys with
    | nil => cases ys <;> simp_all [LIST_REL]
    | cons x xs ih =>
      cases ys with
      | nil => cases hr
      | cons y ys =>
        have he := hr.1
        simp only [rename_var_empty] at he
        cases he
        exact congrArg (List.cons x) (ih ys hr.2)
  rw [evaluate_decs,evaluate_decs,if_pos ⟨hd,hc.2.1⟩,if_pos ⟨hd',hc.2.2⟩]
  exact .inr ⟨hs,Aux.M8PartA.rec_delta source target funs funs' hn
    (fun x hx => lift_rec_certificate_runtime_rel ⟨h,hx,rename_var_empty⟩)⟩

/- HOL4: lift_app_sim (:'ffi) clock D ⇒
  ∀locs funs source target (s:'ffi evalSem$state) s'.
    s.clock ≤ clock ∧ lift_state_rel lift_runtime_rel D s s' ∧
    lift_runtime_env lift_runtime_rel source target ⇒
    lift_eval_refinement lift_runtime_rel D (lift_runtime_env lift_runtime_rel)
      (evaluate_decs s source [Dletrec locs funs])
      (evaluate_decs s' target [compile_dec (Dletrec locs funs)]) -/
theorem compile_dletrec_refinement {φ : Type} (clock : Nat) (D : DR) :
  lift_app_sim (φ := φ) (itself.the_value : itself φ) clock D →
  ∀ locs funs source target (s s' : evalSem.state φ), s.clock ≤ clock ∧
    lift_state_rel lift_runtime_rel D s s' ∧ lift_runtime_env lift_runtime_rel source target →
    lift_eval_refinement lift_runtime_rel D (lift_runtime_env lift_runtime_rel)
      (evaluate_decs s source [Dletrec locs funs])
      (evaluate_decs s' target [compile_dec (Dletrec locs funs)]) := by
  rintro app l fs a b s t ⟨hk,hs,he⟩
  rw [compile_dec]
  split
  · rw [evaluate_decs,evaluate_decs,he.1]
    split
    · exact .inr ⟨hs,Aux.M8PartA.rec_delta a b fs fs rfl
        (fun x _ => (lift_runtime_rel_cases_l.2.2.2.2.2.1 _ _ _ _).mpr
          ⟨_,_,_,rfl,.inr (.inr (.inr ⟨_,_,_,_,rfl,rfl,he⟩))⟩)⟩
    · exact .inl rfl
  · rename_i hn
    by_cases hc : ALL_DISTINCT (fs.map Prod.fst) ∧ EVERY (fun z => check_exp_constructors a.c z.2.2) fs
    · obtain ⟨ts,n,f,ha⟩ : ∃ ts n f, annotate_funs [] fs = (ts,n,f) := ⟨_,_,_,rfl⟩
      obtain ⟨gs,m,ys,w,hl⟩ : ∃ gs m ys w, lift_funs (bind_all (fs.map Prod.fst) str_empty) FEMPTY
          (n,[],bind_all (fs.map Prod.fst) f) (fs.map (fun x => (x.1,x.2.1))) ts = (gs,m,ys,w) :=
        ⟨_,_,_,_,rfl⟩
      obtain ⟨last,hg,hcert⟩ := lower_letrec_certificate clock D app _ _ _ _ _ _ _ _ _ _
        ⟨ha,Aux.M8PartA.every_and (not_not.mp hn) hc.2,hc.1,he,hl⟩
      simp only [ha,hl]
      rw [make_local_evaluates (lift_global_decs_evaluates _ _ _ hg t)]
      exact lift_evaluate_dletrec_refinement _ ⟨hs,hcert⟩
    · left
      rw [evaluate_decs,if_neg hc]

/- HOL4: compile_decs [d] = [compile_dec d] -/
theorem compile_decs_sing (d : dec) : compile_decs [d] = [compile_dec d] := by rfl

/- HOL4: lift_app_sim (:'ffi) clock D ∧ lift_declare_env_rel D ⇒
  ∀(s:'ffi evalSem$state) env ds s' env'.
    s.clock ≤ clock ∧ lift_state_rel lift_runtime_rel D s s' ∧
    lift_runtime_env lift_runtime_rel env env' ⇒
    lift_eval_refinement lift_runtime_rel D (lift_runtime_env lift_runtime_rel)
      (evaluate_decs s env ds) (evaluate_decs s' env' (compile_decs ds)) -/
theorem compile_decs_refinement {φ : Type} (clock : Nat) (D : DR) :
  lift_app_sim (φ := φ) (itself.the_value : itself φ) clock D ∧ lift_declare_env_rel D →
  ∀ (s s' : evalSem.state φ) env env' ds, s.clock ≤ clock ∧
    lift_state_rel lift_runtime_rel D s s' ∧ lift_runtime_env lift_runtime_rel env env' →
    lift_eval_refinement lift_runtime_rel D (lift_runtime_env lift_runtime_rel)
      (evaluate_decs s env ds) (evaluate_decs s' env' (compile_decs ds)) := by
  rintro ⟨app,decl⟩ s t a b ds
  induction ds using (_root_.measure (sizeOf : List dec → Nat)).wf.induction generalizing s t a b with
  | h ds ih =>
    change ∀ xs : List dec, sizeOf xs < sizeOf ds → _ at ih
    rintro ⟨hk,hs,he⟩
    cases ds with
    | nil =>
      rw [compile_decs]
      rw [evaluate_decs,evaluate_decs]
      exact .inr ⟨hs,lift_runtime_env_refl⟩
    | cons d ds =>
      rw [compile_decs]
      refine lift_evaluate_decs_cons_refinement ⟨he,?_,fun u _ v c h =>
        ih ds (by simp; omega) _ _ _ _ ⟨Nat.le_trans h.2.1 hk,h.2.2⟩⟩
      cases d with
      | Dlet => exact compile_dlet_refinement clock D app _ _ _ _ _ _ _ ⟨hk,hs,he⟩
      | Dletrec => exact compile_dletrec_refinement clock D app _ _ _ _ _ _ ⟨hk,hs,he⟩
      | Dmod m xs =>
        rw [compile_dec]
        exact lift_evaluate_dmod_refinement (ih xs (by simp; omega) _ _ _ _ ⟨hk,hs,he⟩)
      | Dlocal xs ys =>
        rw [compile_dec]
        exact lift_evaluate_dlocal_refinement ⟨he,ih xs (by simp; omega) _ _ _ _ ⟨hk,hs,he⟩,
          fun u _ v c h => ih ys (by simp; omega) _ _ _ _ ⟨Nat.le_trans h.2.1 hk,h.2.2⟩⟩
      | _ =>
        rw [compile_dec] <;> try simp
        exact lift_evaluate_decs_runtime_same_refinement clock D
          ⟨lift_evaluate_runtime_same_refinement clock D app,decl⟩ _ _ _ _ _ ⟨hk,hs,he⟩

/- HOL4: (∀r. es ≠ SOME (EvalPending r)) ⇒ do_eval_init vs es (:'ffi) = NONE -/
theorem do_eval_init_not_EvalPending {φ : Type} (vs : List v) (es : Option eval_state) :
  (∀ r, es ≠ some (EvalPending r)) →
  do_eval_init vs es (itself.the_value : itself φ) = none := by
  rcases es with _|(_|_|_|_) <;> simp [evalSem.do_eval_init]

/- HOL4: (∀r. es ≠ SOME (EvalPending r)) ∧ (∀r. es ≠ SOME (EvalRun r)) ⇒
  do_eval_fail vs es = NONE ∧ eval_result es x = x -/
theorem do_eval_fail_not_EvalPending (vs : List v) (es : Option eval_state) :
  (∀ r, es ≠ some (EvalPending r)) ∧ (∀ r, es ≠ some (EvalRun r)) →
  do_eval_fail vs es = none ∧ eval_result es x = x := by
  rcases es with _|(_|_|_|_) <;> simp [do_eval_fail,eval_result]

/- HOL4: lift_eval_result_rel R D (LIST_REL R)
    (evaluate (s:'ffi evalSem$state) env (REVERSE es))
    (evaluate s' env' (REVERSE es')) ∧
  (∀(t:'ffi evalSem$state) t' vs vs'.
    lift_state_rel R D t t' ∧ LIST_REL R vs vs' ⇒
    lift_eval_result_rel R D
      [HOL4 proof text removed]
      (do_eval_res vs t) (do_eval_res vs' t')) ∧
  (∀(t:'ffi evalSem$state) t' env1 env1' decs decs'.
    t.clock < s.clock ∧ lift_state_rel R D t t' ∧ E env1 env1' ∧ P decs decs' ⇒
    lift_eval_refinement R D
      (λdelta delta'.
        E (extend_dec_env delta env1) (extend_dec_env delta' env1'))
      (evaluate_decs t env1 decs) (evaluate_decs t' env1' decs')) ∧
  (∀eval_state eval_state' env1 env1'.
    D eval_state eval_state' ∧ E env1 env1' ⇒
    OPTREL (λ(v,next_state) (v',next_state').
      R v v' ∧ D next_state next_state')
      (declare_env eval_state env1) (declare_env eval_state' env1')) ∧
  (∀prior prior' current current'.
    D prior prior' ∧ D current current' ⇒
    D (reset_env_generation prior current)
      (reset_env_generation prior' current')) ∧
  lift_no_init D ⇒
  lift_eval_refinement R D (LIST_REL R)
    (evaluate s env [App Eval es]) (evaluate s' env' [App Eval es']) -/
theorem lift_evaluate_eval_decs_refinement {φ : Type} (s s' : evalSem.state φ) (env env' : sem_env v) (es es' : List exp)
    (E : EnvV → EnvV → Prop) (P : List dec → List dec → Prop) :
  lift_eval_result_rel R D (LIST_REL R) (evaluate s env (REVERSE es)) (evaluate s' env' (REVERSE es')) ∧
  (∀ (t t' : evalSem.state φ) vs vs',
    lift_state_rel R D t t' ∧ LIST_REL R vs vs' →
    lift_eval_result_rel R D (fun x y => E x.1 y.1 ∧ P x.2 y.2)
      (do_eval_res vs t) (do_eval_res vs' t')) ∧
  (∀ (t t' : evalSem.state φ) env1 env1' decs decs',
    t.clock < s.clock ∧ lift_state_rel R D t t' ∧ E env1 env1' ∧ P decs decs' →
    lift_eval_refinement R D
      (fun delta delta' => E (extend_dec_env delta env1) (extend_dec_env delta' env1'))
      (evaluate_decs t env1 decs) (evaluate_decs t' env1' decs')) ∧
  (∀ eval_state eval_state' env1 env1',
    D eval_state eval_state' ∧ E env1 env1' →
    OPTREL (fun x y => R x.1 y.1 ∧ D x.2 y.2)
      (declare_env eval_state env1) (declare_env eval_state' env1')) ∧
  (∀ prior prior' current current',
    D prior prior' ∧ D current current' →
    D (reset_env_generation prior current) (reset_env_generation prior' current')) ∧
  lift_no_init D →
  lift_eval_refinement R D (LIST_REL R) (evaluate s env [App Eval es]) (evaluate s' env' [App Eval es']) := by
  rintro ⟨h,hr,hd,hv,hg,hn⟩
  haveI : Nonempty φ := ⟨s.ffi.ffi_state⟩
  obtain ⟨t,r,u,q,he,hf,hs,hh⟩ := Aux.M8PartA.outcome h
  have hc := evalSem.evaluate_clock.1 _ _ _ _ _ he
  rw [evaluate,evaluate,(evalSem.fix_clock_evaluate s _ _ []).1,
    (evalSem.fix_clock_evaluate s' _ _ []).1,he,hf]
  rcases hh with ⟨xs,ys,rfl,rfl,hl⟩|⟨x,y,rfl,rfl,hr⟩|⟨a,rfl,rfl⟩
  · simp only [reduceCtorEq,if_false,if_true]
    obtain ⟨n1,n2,n3,n4⟩ := hn _ _ hs.2.2.2.2.2.1
    rw [do_eval_init_not_EvalPending _ _ n1,do_eval_init_not_EvalPending _ _ n2,
      (do_eval_fail_not_EvalPending (x := Conv none []) _ _ ⟨n1,n3⟩).1,
      (do_eval_fail_not_EvalPending (x := Conv none []) _ _ ⟨n2,n4⟩).1]
    dsimp only
    rw [evalSem.fix_clock_do_eval_res t,evalSem.fix_clock_do_eval_res u]
    obtain ⟨t1,r1,u1,q1,he1,hf1,hs1,hh1⟩ := Aux.M8PartA.outcome (hr _ _ _ _ ⟨hs,Aux.M8PartA.rel_rev hl⟩)
    have hc1 : t1.clock = t.clock := by
      have := evalSemProps.do_eval_res_clock (REVERSE xs) t
      rw [he1] at this
      exact this
    rw [he1,hf1]
    rcases hh1 with ⟨⟨e1,d1⟩,⟨e2,d2⟩,rfl,rfl,hE,hP⟩|⟨x,y,rfl,rfl,hr⟩|⟨a,rfl,rfl⟩
    · dsimp only
      rw [← hs1.1]
      split
      · exact .inr ⟨hs1,rfl⟩
      · rename_i hz
        have hlt : (dec_clock t1).clock = t1.clock - 1 := rfl
        rw [(evalSem.fix_clock_evaluate (dec_clock t1) e1 [] d1).2,
          (evalSem.fix_clock_evaluate (dec_clock u1) e2 [] d2).2]
        rcases hd (dec_clock t1) (dec_clock u1) e1 e2 d1 d2 ⟨by omega,lift_state_rel_dec_clock hs1,hE,hP⟩ with h|h
        · generalize evaluate_decs (dec_clock t1) e1 d1 = a at *
          obtain ⟨t',r⟩ := a
          change r = _ at h
          subst r
          exact .inl rfl
        obtain ⟨t2,r2,u2,q2,he2,hf2,hs2,hh2⟩ := Aux.M8PartA.outcome h
        rw [he2,hf2]
        have hgg := hg _ _ _ _ ⟨hs.2.2.2.2.2.1,hs2.2.2.2.2.2.1⟩
        rcases hh2 with ⟨x,y,rfl,rfl,hxy⟩|⟨x,y,rfl,rfl,hr⟩|⟨a,rfl,rfl⟩
        · have hdc := hv _ _ _ _ ⟨hs2.2.2.2.2.2.1,hxy⟩
          dsimp only
          generalize evalSem.declare_env t2.eval_state (extend_dec_env x e1) = a at *
          generalize evalSem.declare_env u2.eval_state (extend_dec_env y e2) = b at *
          rcases a with _|⟨x1,s1⟩ <;> rcases b with _|⟨y1,s2⟩ <;> simp only [OPTREL] at hdc
          · exact .inl rfl
          · dsimp only
            rw [(do_eval_fail_not_EvalPending (x := x1) (REVERSE xs) _ ⟨n1,n3⟩).2,
              (do_eval_fail_not_EvalPending (x := y1) (REVERSE ys) _ ⟨n2,n4⟩).2]
            obtain ⟨hc,hffi,ho,hn,hx,hD,hrefs⟩ := hs2
            exact .inr ⟨⟨hc,hffi,ho,hn,hx,hg _ _ _ _ ⟨hs.2.2.2.2.2.1,hdc.2⟩,hrefs⟩,hdc.1,trivial⟩
        · obtain ⟨hc,hffi,ho,hn,hx,hD,hrefs⟩ := hs2
          exact .inr ⟨⟨hc,hffi,ho,hn,hx,hgg,hrefs⟩,hr⟩
        · exact .inr ⟨hs2,rfl⟩
    · exact .inr ⟨hs1,hr⟩
    · exact .inr ⟨hs1,rfl⟩
  · exact .inr ⟨hs,hr⟩
  · exact .inr ⟨hs,rfl⟩

/- HOL4: lift_app_sim (:'ffi) clock D ∧ lift_declare_env_rel D ⇒
  ∀decs decs' (s:'ffi evalSem$state) s' env env'.
    s.clock ≤ clock ∧ lift_state_rel lift_runtime_rel D s s' ∧
    lift_runtime_env lift_runtime_rel env env' ∧
    (decs' = decs ∨ decs' = compile_decs decs) ⇒
    lift_eval_refinement lift_runtime_rel D (lift_runtime_env lift_runtime_rel)
      (evaluate_decs s env decs) (evaluate_decs s' env' decs') -/
theorem lift_evaluate_decs_compiled_refinement {φ : Type} (clock : Nat) (D : DR) :
  lift_app_sim (φ := φ) (itself.the_value : itself φ) clock D ∧ lift_declare_env_rel D →
  ∀ decs decs' (s s' : evalSem.state φ) env env',
    s.clock ≤ clock ∧ lift_state_rel lift_runtime_rel D s s' ∧
    lift_runtime_env lift_runtime_rel env env' ∧ (decs' = decs ∨ decs' = compile_decs decs) →
    lift_eval_refinement lift_runtime_rel D (lift_runtime_env lift_runtime_rel)
      (evaluate_decs s env decs) (evaluate_decs s' env' decs') := by
  rintro ⟨ha,hd⟩ ds ds' s s' env env' ⟨hc,hs,he,rfl|rfl⟩
  · exact lift_evaluate_decs_runtime_same_refinement clock D
      ⟨lift_evaluate_runtime_same_refinement clock D ha,hd⟩ _ _ _ _ _ ⟨hc,hs,he⟩
  · exact compile_decs_refinement clock D ⟨ha,hd⟩ _ _ _ _ _ ⟨hc,hs,he⟩

/- HOL4: (∀decs decs'. P decs decs' ⇒ decs' = decs ∨ decs' = compile_decs decs) ∧
  (∀(t:'ffi evalSem$state) t' vs vs'.
    lift_state_rel lift_runtime_rel D t t' ∧ LIST_REL lift_runtime_rel vs vs' ⇒
    lift_eval_result_rel lift_runtime_rel D
      (λ(env,decs) (env',decs').
        lift_runtime_env lift_runtime_rel env env' ∧ P decs decs')
      (do_eval_res vs t) (do_eval_res vs' t')) ∧
  lift_declare_env_rel D ∧
  (∀prior prior' current current'.
    D prior prior' ∧ D current current' ⇒
    D (reset_env_generation prior current)
      (reset_env_generation prior' current')) ∧
  lift_no_init D ⇒
  ∀clock. lift_app_sim (:'ffi) clock D -/
theorem lift_evaluate_runtime_compiled_app_refinement {φ : Type} (D : DR) (P : List dec → List dec → Prop) :
  (∀ decs decs', P decs decs' → decs' = decs ∨ decs' = compile_decs decs) ∧
  (∀ (t t' : evalSem.state φ) vs vs',
    lift_state_rel lift_runtime_rel D t t' ∧ LIST_REL lift_runtime_rel vs vs' →
    lift_eval_result_rel lift_runtime_rel D
      (fun x y => lift_runtime_env lift_runtime_rel x.1 y.1 ∧ P x.2 y.2)
      (do_eval_res vs t) (do_eval_res vs' t')) ∧
  lift_declare_env_rel D ∧
  (∀ prior prior' current current',
    D prior prior' ∧ D current current' →
    D (reset_env_generation prior current) (reset_env_generation prior' current')) ∧
  lift_no_init D → ∀ clock, lift_app_sim (φ := φ) (itself.the_value : itself φ) clock D := by
  rintro ⟨hp,hev,hd,hr,hn⟩ k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rintro o es fs s t a b ⟨hk,hs,h⟩
    rcases h with h|h
    · haveI : Nonempty φ := ⟨s.ffi.ffi_state⟩
      generalize he : evaluate s a (REVERSE es) = z at h
      obtain ⟨u,r⟩ := z
      change r = _ at h
      subst r
      rw [evaluate,(evalSem.fix_clock_evaluate s _ _ []).1,he]
      exact .inl rfl
    by_cases hcall : o = Opapp ∨ o = ThunkOp ForceThunk
    · refine lift_evaluate_runtime_call_refinement k D s t a b o es fs ⟨hcall,h,?_,?_,?_⟩
      · rintro src x e tgt d v w ⟨hc,hv⟩ u z ⟨hl,hu⟩
        exact lift_function_certificate_body_refinement (s.clock-1) D (ih _ (by omega))
          _ _ _ _ _ _ _ s ⟨by omega,hc,hv⟩ u z ⟨hl,hu⟩
      · rintro src gs tgt gs' r f f' x e d v w ⟨hc,h1,h2,h3,hv⟩ u z ⟨hl,hu⟩
        exact lift_rec_certificate_body_refinement (s.clock-1) D (ih _ (by omega))
          _ _ _ _ _ _ _ _ _ _ _ _ s ⟨by omega,hc,h1,h2,h3,hv⟩ u z ⟨hl,hu⟩
      · rintro src tgt e he u z ⟨hl,hu⟩
        exact lift_evaluate_runtime_same_refinement u.clock D (ih _ (by omega))
          e u z src tgt ⟨Nat.le_refl _,hu,he⟩
    by_cases ho : o = Eval
    · subst o
      refine lift_evaluate_eval_decs_refinement s t a b es fs (lift_runtime_env lift_runtime_rel) P
        ⟨h,hev,?_,hd,hr,hn⟩
      rintro u z src tgt ds ds' ⟨hl,hu,he,hh⟩
      exact lift_eval_refinement_mono ⟨fun _ _ h => lift_runtime_env_extend ⟨he,h⟩,
        lift_evaluate_decs_compiled_refinement u.clock D ⟨ih _ (by omega),hd⟩
          ds ds' u z src tgt ⟨Nat.le_refl _,hu,he,hp _ _ hh⟩⟩
    by_cases hptr : o = PtrEq
    · subst o
      have H := lift_evaluate_ptr_eq (lift_closure_certificate lift_runtime_rel)
        (lift_runtime_env lift_runtime_rel) D s t a b es fs
      rw [lift_runtime_rel_value_rel] at H
      exact H h
    have H := lift_evaluate_simple (lift_closure_certificate lift_runtime_rel)
      (lift_runtime_env lift_runtime_rel) D s t a b o es fs
    rw [lift_runtime_rel_value_rel] at H
    exact H ⟨fun e => hcall (.inl e),fun e => hcall (.inr e),ho,hptr,hs,h⟩

/- HOL4: lift_no_init lift_eval_decs_state_rel -/
theorem lift_eval_decs_state_rel_no_init : lift_no_init lift_eval_decs_state_rel := by
  rintro a b ⟨rfl,h⟩
  refine ⟨?_,?_,?_,?_⟩ <;> intro r he <;>
    obtain ⟨ev,hv⟩ := h _ he <;> cases hv

/- HOL4: lift_eval_decs_state_rel prior prior' ∧
  lift_eval_decs_state_rel current current' ⇒
  lift_eval_decs_state_rel (reset_env_generation prior current)
    (reset_env_generation prior' current') -/
theorem lift_eval_decs_state_rel_reset : lift_eval_decs_state_rel prior prior' ∧
  lift_eval_decs_state_rel current current' →
  lift_eval_decs_state_rel (reset_env_generation prior current)
    (reset_env_generation prior' current') := by
  rintro ⟨⟨rfl,hp⟩,⟨rfl,hc⟩⟩
  refine ⟨rfl,?_⟩
  rcases prior with _|p
  · exact hc
  obtain ⟨a,rfl⟩ := hp p rfl
  rcases current with _|c
  · simp [evalSem.reset_env_generation]
  obtain ⟨b,rfl⟩ := hc c rfl
  simp [evalSem.reset_env_generation]

/- HOL4: lift_declare_env_rel lift_eval_decs_state_rel -/
theorem lift_eval_decs_state_rel_declare_env : lift_declare_env_rel lift_eval_decs_state_rel := by
  rintro s t a b ⟨⟨rfl,h⟩,he⟩
  cases s with
  | none => trivial
  | some e =>
    obtain ⟨d,rfl⟩ := h e rfl
    refine ⟨(lift_runtime_rel_cases_l.2.2.2.2.2.2 _ _ _).mpr ⟨b,rfl,he⟩,rfl,?_⟩
    intro x hx; cases hx; exact ⟨_,rfl⟩

/- HOL4: lift_eval_decs_state_rel es es ∧
  do_eval vs es = SOME (env,decs,next_state) ⇒
  lift_eval_decs_state_rel next_state next_state -/
theorem lift_eval_decs_state_rel_do_eval_state : lift_eval_decs_state_rel es es ∧
  do_eval vs es = some (env,decs,next_state) →
  lift_eval_decs_state_rel next_state next_state := by
  rintro ⟨⟨_,hs⟩,h⟩
  cases es with
  | none => simp [evalSem.do_eval] at h
  | some a =>
    obtain ⟨s,rfl⟩ := hs a rfl
    obtain ⟨_,_,_,_,_,_,_,rfl⟩ := do_eval_decs_shape _ _ _ h
    simp only [evalSem.do_eval] at h
    split at h
    · cases h
    · split at h
      · cases h
        exact ⟨rfl,by simp⟩
      · cases h

/- HOL4: lift_eval_decs_state_rel es es' ∧ LIST_REL lift_runtime_rel vs vs' ⇒
  OPTREL (λ(env,decs,next_state) (env',decs',next_state').
    lift_runtime_env lift_runtime_rel env env' ∧ decs = decs' ∧
    lift_eval_decs_state_rel next_state next_state')
    (do_eval vs es) (do_eval vs' es') -/
theorem lift_eval_decs_state_rel_do_eval (es es' : Option eval_state) (vs vs' : List v) :
  lift_eval_decs_state_rel es es' ∧ LIST_REL lift_runtime_rel vs vs' →
  OPTREL (fun (x y : EnvV × List dec × Option eval_state) =>
    lift_runtime_env lift_runtime_rel x.1 y.1 ∧ x.2.1 = y.2.1 ∧
    lift_eval_decs_state_rel x.2.2 y.2.2) (do_eval vs es) (do_eval vs' es') := by
  rintro ⟨⟨rfl,h⟩,hv⟩
  cases es with
  | none => simp [evalSem.do_eval,OPTREL]
  | some a =>
    obtain ⟨s,rfl⟩ := h a rfl
    rw [← lift_runtime_rel_value_rel] at hv
    have he := lift_value_rel_do_eval_decs _ _ s _ _ hv
    cases hx : evalSem.do_eval vs (some (EvalDecs s)) with
    | none =>
      rw [hx] at he
      cases hy : evalSem.do_eval vs' (some (EvalDecs s)) <;> rw [hy] at he
      · trivial
      · cases he
    | some x =>
      obtain ⟨env,ds,es⟩ := x
      rw [hx] at he
      cases hy : evalSem.do_eval vs' (some (EvalDecs s)) <;> rw [hy] at he
      · cases he
      · obtain ⟨hen,hd,hs⟩ := he
        exact ⟨hen,hd,hs,(lift_eval_decs_state_rel_do_eval_state ⟨⟨rfl,h⟩,hx⟩).2⟩

/- HOL4: lift_state_rel lift_runtime_rel lift_eval_decs_state_rel
    (s:'ffi evalSem$state) s' ∧ LIST_REL lift_runtime_rel vs vs' ⇒
  lift_eval_result_rel lift_runtime_rel lift_eval_decs_state_rel
    (λ(env,decs) (env',decs').
      lift_runtime_env lift_runtime_rel env env' ∧ decs = decs')
    (do_eval_res vs s) (do_eval_res vs' s') -/
theorem lift_eval_decs_state_rel_do_eval_res (s s' : evalSem.state φ) (vs vs' : List v) :
  lift_state_rel lift_runtime_rel lift_eval_decs_state_rel s s' ∧ LIST_REL lift_runtime_rel vs vs' →
  lift_eval_result_rel lift_runtime_rel lift_eval_decs_state_rel
    (fun x y => lift_runtime_env lift_runtime_rel x.1 y.1 ∧ x.2 = y.2)
    (do_eval_res vs s) (do_eval_res vs' s') := by
  rintro ⟨h,hv⟩
  have he := h.2.2.2.2.2.1
  obtain ⟨ha,hb,hc,hd⟩ := lift_eval_decs_state_rel_no_init _ _ he
  exact lift_do_eval_res _ _ _ Eq _ _ _ _
    ⟨h,hc,hd,ha,hb,lift_eval_decs_state_rel_do_eval _ _ _ _ ⟨he,hv⟩⟩

/- HOL4: ∀clock. lift_app_sim (:'ffi) clock lift_eval_decs_state_rel -/
theorem lift_evaluate_app_decs_state_refinement : ∀ clock, lift_app_sim (itself.the_value : itself φ) clock lift_eval_decs_state_rel := by
  exact lift_evaluate_runtime_compiled_app_refinement _ Eq
    ⟨fun _ _ h => .inl h.symm, fun _ _ _ _ => lift_eval_decs_state_rel_do_eval_res _ _ _ _,
     lift_eval_decs_state_rel_declare_env,fun _ _ _ _ => lift_eval_decs_state_rel_reset,
     lift_eval_decs_state_rel_no_init⟩

/- HOL4: (∀clock. lift_eval_result_rel R D E
    (evaluate_decs ((s:'ffi evalSem$state) with clock := clock) env prog)
    (evaluate_decs (s' with clock := clock) env' prog')) ⇒
  semantics_determ s env prog outcome ⇒ semantics_determ s' env' prog' outcome -/
theorem lift_semantics_determ_refinement {φ : Type} (s s' : evalSem.state φ) (env env' : sem_env v) (prog prog' : List dec) :
  (∀ clock : Nat, lift_eval_result_rel R D E
    (evaluate_decs {s with clock := clock} env prog)
    (evaluate_decs {s' with clock := clock} env' prog')) ∧
  semantics_determ s env prog outcome → semantics_determ s' env' prog' outcome := by
  rintro ⟨h,ho⟩
  have ha : ∀ k, (evaluate_prog_with_clock s env k prog).1 =
      (evaluate_prog_with_clock s' env' k prog').1 ∧
      lift_result_rel E R (evaluate_prog_with_clock s env k prog).2
        (evaluate_prog_with_clock s' env' k prog').2 := by
    intro k
    simp only [evaluate_prog_with_clock]
    exact ⟨(h k).1.2.1,(h k).2⟩
  have ht : ∀ k a, (evaluate_prog_with_clock s env k prog).2 = Rerr (Rabort a) →
      (evaluate_prog_with_clock s' env' k prog').2 = Rerr (Rabort a) := by
    intro k a he
    have hr := (ha k).2
    rw [he] at hr
    simpa using lift_result_rel_cases.mp hr
  cases outcome with
  | Fail =>
    rw [semantics_determ] at ho ⊢
    exact ho.imp fun k => ht k _
  | Diverge trace =>
    rw [semantics_determ] at ho ⊢
    refine ⟨?_,?_⟩
    · intro k
      obtain ⟨f,hf⟩ := ho.1 k
      exact ⟨_,Prod.ext rfl (ht k _ (congrArg Prod.snd hf))⟩
    · have eq := fun k => (ha k).1
      simp only [← eq]
      exact ho.2
  | Terminate oc io =>
    rw [semantics_determ] at ho ⊢
    obtain ⟨k,f,r,hk,hc,hi,hn⟩ := ho
    obtain ⟨hf,hr⟩ := ha k
    rw [hk] at hf hr
    dsimp only at hf hr
    refine ⟨k,f,_,Prod.ext hf.symm rfl,?_,hi,?_⟩ <;>
      rcases lift_result_rel_cases.mp hr with ⟨x,y,rfl,hy,_⟩|⟨x,y,rfl,hy,_⟩|⟨x,rfl,hy⟩ <;>
      simp only [hy] <;> first | exact hc | exact hn | simp_all

/- HOL4: (∀clock. lift_app_sim (:'ffi) clock D) ∧ lift_declare_env_rel D ∧
  lift_state_rel lift_runtime_rel D (s:'ffi evalSem$state) s' ∧
  lift_runtime_env lift_runtime_rel env env' ∧
  (prog' = prog ∨ prog' = compile_decs prog) ∧
  ¬semantics_determ s env prog Fail ∧ semantics_determ s env prog outcome ⇒
  semantics_determ s' env' prog' outcome -/
theorem lift_semantics_compiled {φ : Type} (s s' : evalSem.state φ) (env env' : sem_env v) (prog prog' : List dec) (outcome : ffi.behaviour) (D : DR) :
  (∀ clock, lift_app_sim (φ := φ) (itself.the_value : itself φ) clock D) ∧ lift_declare_env_rel D ∧
  lift_state_rel lift_runtime_rel D s s' ∧ lift_runtime_env lift_runtime_rel env env' ∧
  (prog' = prog ∨ prog' = compile_decs prog) ∧
  ¬ semantics_determ s env prog ffi.behaviour.Fail ∧ semantics_determ s env prog outcome →
  semantics_determ s' env' prog' outcome := by
  rintro ⟨ha,hd,hs,he,hp,hf,ho⟩
  apply lift_semantics_determ_refinement s s' env env' prog prog'
    (R := lift_runtime_rel) (D := D) (E := lift_runtime_env lift_runtime_rel)
  refine ⟨?_,ho⟩
  intro k
  have hr : lift_state_rel lift_runtime_rel D {s with clock := k} {s' with clock := k} :=
    ⟨rfl,hs.2⟩
  apply lift_eval_refinement_nonfailure
  exact ⟨lift_evaluate_decs_compiled_refinement k D ⟨ha k,hd⟩ _ _ _ _ _ _
    ⟨Nat.le_refl k,hr,he,hp⟩,fun h => hf (by rw [semantics_determ]; exact ⟨k,h⟩)⟩

/- HOL4: (∀x. (s:'ffi evalSem$state).eval_state = SOME x ⇒ ∃ev. x = EvalDecs ev) ∧
  ¬semantics_determ s env prog Fail ∧ semantics_determ s env prog outcome ⇒
  semantics_determ s env (compile_decs prog) outcome -/
theorem compile_semantics {φ : Type} (s : evalSem.state φ) (env : sem_env v) (prog : List dec) (outcome : ffi.behaviour) :
  (∀ x, s.eval_state = some x → ∃ ev, x = EvalDecs ev) ∧
  ¬ semantics_determ s env prog ffi.behaviour.Fail ∧ semantics_determ s env prog outcome →
  semantics_determ s env (compile_decs prog) outcome := by
  rintro ⟨h,hf,ho⟩
  exact lift_semantics_compiled s s env env prog _ outcome lift_eval_decs_state_rel
    ⟨lift_evaluate_app_decs_state_refinement,lift_eval_decs_state_rel_declare_env,
      lift_runtime_state_refl ⟨rfl,h⟩,lift_runtime_env_refl,.inr rfl,hf,ho⟩

/- HOL4: lift_no_init (lift_adjust_decs_rel C) -/
theorem lift_adjust_decs_rel_no_init (C : compiler_fun) : lift_no_init (lift_adjust_decs_rel C) := by
  rintro a b ⟨rfl,h⟩
  rcases a with _|(_|_|_|_) <;> simp_all [decs_factor_es,adjust_es]

/- HOL4: lift_adjust_decs_rel C prior prior' ∧
  lift_adjust_decs_rel C current current' ⇒
  lift_adjust_decs_rel C (reset_env_generation prior current)
    (reset_env_generation prior' current') -/
theorem lift_adjust_decs_rel_reset (C : compiler_fun) : lift_adjust_decs_rel C prior prior' ∧
  lift_adjust_decs_rel C current current' →
  lift_adjust_decs_rel C (reset_env_generation prior current)
    (reset_env_generation prior' current') := by
  rintro ⟨⟨rfl,hp⟩,⟨rfl,hc⟩⟩
  rcases prior with _|(_|_|_|_) <;> rcases current with _|(_|_|_|_) <;>
    simp_all [lift_adjust_decs_rel,decs_factor_es,adjust_es,adjust_decs,
      evalSem.reset_env_generation,decs_factor]

/- HOL4: lift_declare_env_rel (lift_adjust_decs_rel C) -/
theorem lift_adjust_decs_rel_declare_env (C : compiler_fun) : lift_declare_env_rel (lift_adjust_decs_rel C) := by
  rintro s t a b ⟨⟨rfl,h⟩,he⟩
  cases s with
  | none => trivial
  | some e =>
    cases e <;> simp [decs_factor_es] at h
    rename_i d
    refine ⟨(lift_runtime_rel_cases_l.2.2.2.2.2.2 _ _ _).mpr ⟨b,rfl,he⟩,rfl,?_⟩
    exact h

/- HOL4: lift_adjust_decs_rel C es es' ∧ LIST_REL lift_runtime_rel vs vs' ⇒
  OPTREL (λ(env,decs,next_state) (env',decs',next_state').
    lift_runtime_env lift_runtime_rel env env' ∧ decs' = compile_decs decs ∧
    lift_adjust_decs_rel C next_state next_state')
    (do_eval vs es) (do_eval vs' es') -/
theorem lift_adjust_decs_rel_do_eval (C : compiler_fun) (es es' : Option eval_state)
    (vs vs' : List v) : lift_adjust_decs_rel C es es' ∧ LIST_REL lift_runtime_rel vs vs' →
  OPTREL (fun (x y : EnvV × List dec × Option eval_state) =>
    lift_runtime_env lift_runtime_rel x.1 y.1 ∧ y.2.1 = compile_decs x.2.1 ∧
    lift_adjust_decs_rel C x.2.2 y.2.2) (do_eval vs es) (do_eval vs' es') := by
  rintro ⟨⟨rfl,hs⟩,hv⟩
  have he : lift_eval_decs_state_rel es es := by
    refine ⟨rfl,?_⟩
    rintro x rfl
    cases x <;> simp_all [decs_factor_es]
  have hr := lift_eval_decs_state_rel_do_eval _ _ _ _ ⟨he,hv⟩
  rw [show Option.map _ es = OPTION_MAP (adjust_es compile_decs C) es from rfl,
      do_eval_adjust_decs _ _ _ _ hs]
  cases hx : evalSem.do_eval vs es <;> cases hy : evalSem.do_eval vs' es <;>
    rw [hx,hy] at hr
  · trivial
  · cases hr
  · cases hr
  · rename_i a b
    obtain ⟨u,ds,t⟩ := a
    obtain ⟨w,ds',t'⟩ := b
    obtain ⟨hen,hd,ht,_⟩ := hr
    dsimp at hd ht
    subst ds' t'
    exact ⟨hen,rfl,rfl,do_eval_decs_factor _ _ _ _ _ _ _ ⟨hx,hs⟩⟩

/- HOL4: decs_factor_st compile_decs C (s:'ffi evalSem$state) ∧
  ¬ semantics_determ s env prog Fail ∧
  semantics_determ s env prog outcome ⇒
  semantics_determ (s with eval_state updated_by
                      OPTION_MAP (adjust_es compile_decs C))
    env prog outcome -/
theorem compile_semantics_decs (C : compiler_fun) : decs_factor_st compile_decs C s ∧
  ¬ semantics_determ s env prog ffi.behaviour.Fail ∧ semantics_determ s env prog outcome →
  semantics_determ {s with eval_state := s.eval_state.map (adjust_es compile_decs C)}
    env prog outcome := by
  rintro ⟨h,hf,ho⟩
  have hi := lift_adjust_decs_rel_no_init C
  have hd := lift_adjust_decs_rel_declare_env C
  apply lift_semantics_compiled s _ env env prog prog outcome (lift_adjust_decs_rel C)
  refine ⟨?_,hd,?_,lift_runtime_env_refl,.inl rfl,hf,ho⟩
  · apply lift_evaluate_runtime_compiled_app_refinement _ (fun x y => y = compile_decs x)
    refine ⟨fun _ _ he => .inr he,?_,hd,fun _ _ _ _ => lift_adjust_decs_rel_reset C,hi⟩
    rintro t t' vs vs' ⟨ht,hv⟩
    have he := ht.2.2.2.2.2.1
    obtain ⟨ha,hb,hc,hd'⟩ := hi _ _ he
    exact lift_do_eval_res _ _ _ (fun x y => y = compile_decs x) _ _ _ _
      ⟨ht,hc,hd',ha,hb,lift_adjust_decs_rel_do_eval C _ _ _ _ ⟨he,hv⟩⟩
  · have hs := lift_runtime_state_refl (s := s) (D := Eq) rfl
    exact ⟨rfl,rfl,rfl,rfl,rfl,⟨rfl,h⟩,hs.2.2.2.2.2.2⟩


end source_lift_constsProof

