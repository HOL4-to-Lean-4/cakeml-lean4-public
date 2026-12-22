import CakeML.Semantics.AltSemantics.SmallStep

noncomputable section
open Classical

namespace bigStep
open HOL ast semanticPrimitives «namespace» misc

mutual
/- HOL4: (! ck env l s. T ⇒ evaluate ck env s (Lit l) (s, Rval (Litv l))) -/
inductive evaluate {φ : Type} (ck : Prop) : sem_env v → state φ → exp → state φ × result v v → Prop where
  /- HOL4: (! ck env l s. T ⇒ evaluate ck env s (Lit l) (s, Rval (Litv l))) -/
  | lit {env : sem_env semanticPrimitives.v} {l} {s : state φ} :
      evaluate ck env s (Lit l) (s, Rval (Litv l))
  /- HOL4: (! ck env e s1 s2 v. (evaluate ck s1 env e (s2, Rval v)) ⇒ evaluate ck s1 env (Raise e) (s2, Rerr (Rraise v))) -/
  | raiseVal {env : state φ} {e} {s1 : sem_env semanticPrimitives.v} {s2 : state φ} {v} :
      evaluate ck s1 env e (s2, Rval v) →
      evaluate ck s1 env (Raise e) (s2, Rerr (Rraise v))
  /- HOL4: (! ck env e s1 s2 err. (evaluate ck s1 env e (s2, Rerr err)) ⇒ evaluate ck s1 env (Raise e) (s2, Rerr err)) -/
  | raiseErr {env : state φ} {e} {s1 : sem_env semanticPrimitives.v} {s2 : state φ} {err} :
      evaluate ck s1 env e (s2, Rerr err) →
      evaluate ck s1 env (Raise e) (s2, Rerr err)
  /- HOL4: (! ck s1 s2 env e v pes. (evaluate ck s1 env e (s2, Rval v)) ⇒ evaluate ck s1 env (Handle e pes) (s2, Rval v)) -/
  | handleVal {s1 : sem_env semanticPrimitives.v} {s2 : state φ} {env : state φ} {e} {v} {pes} :
      evaluate ck s1 env e (s2, Rval v) →
      evaluate ck s1 env (Handle e pes) (s2, Rval v)
  /- HOL4: (! ck s1 s2 env e pes v bv. (evaluate ck env s1 e (s2, Rerr (Rraise v)) ∧ evaluate_match ck env s2 v pes v bv ∧ can_pmatch_all env.c s2.refs (MAP FST pes) v) ⇒ evaluate ck env s1 (Handle e pes) bv) -/
  | handleRaise {s1 : state φ} {s2 : state φ} {env : sem_env semanticPrimitives.v} {e} {pes} {v} {bv} :
      evaluate ck env s1 e (s2, Rerr (Rraise v)) →
      evaluate_match ck env s2 v pes v bv →
      can_pmatch_all env.c s2.refs (MAP Prod.fst pes) v →
      evaluate ck env s1 (Handle e pes) bv
  /- HOL4: (! ck s1 s2 env e pes a. (evaluate ck env s1 e (s2, Rerr (Rabort a))) ⇒ evaluate ck env s1 (Handle e pes) (s2, Rerr (Rabort a))) -/
  | handleAbort {s1 : state φ} {s2 : state φ} {env : sem_env semanticPrimitives.v} {e} {pes} {a} :
      evaluate ck env s1 e (s2, Rerr (Rabort a)) →
      evaluate ck env s1 (Handle e pes) (s2, Rerr (Rabort a))
  /- HOL4: (! ck s1 s2 env e pes v. (evaluate ck env s1 e (s2, Rerr (Rraise v)) ∧ ~ (can_pmatch_all env.c s2.refs (MAP FST pes) v)) ⇒ evaluate ck env s1 (Handle e pes) (s2, Rerr (Rabort Rtype_error))) -/
  | handleBadMatch {s1 : state φ} {s2 : state φ} {env : sem_env semanticPrimitives.v} {e} {pes} {v} :
      evaluate ck env s1 e (s2, Rerr (Rraise v)) →
      ¬ (can_pmatch_all env.c s2.refs (MAP Prod.fst pes) v) →
      evaluate ck env s1 (Handle e pes) (s2, Rerr (Rabort Rtype_error))
  /- HOL4: (! ck env cn es vs s s' v. (do_con_check env.c cn (LENGTH es) ∧ (build_conv env.c cn (REVERSE vs) = SOME v) ∧ evaluate_list ck env s (REVERSE es) (s', Rval vs)) ⇒ evaluate ck env s (Con cn es) (s', Rval v)) -/
  | conVal {env : sem_env semanticPrimitives.v} {cn} {es} {vs} {s : state φ} {s' : state φ} {v} :
      do_con_check env.c cn (LENGTH es) →
      build_conv env.c cn (REVERSE vs) = some v →
      evaluate_list ck env s (REVERSE es) (s', Rval vs) →
      evaluate ck env s (Con cn es) (s', Rval v)
  /- HOL4: (! ck env cn es s. (~ (do_con_check env.c cn (LENGTH es))) ⇒ evaluate ck env s (Con cn es) (s, Rerr (Rabort Rtype_error))) -/
  | conBad {env : sem_env semanticPrimitives.v} {cn} {es} {s : state φ} :
      ¬ (do_con_check env.c cn (LENGTH es)) →
      evaluate ck env s (Con cn es) (s, Rerr (Rabort Rtype_error))
  /- HOL4: (! ck env cn es err s s'. (do_con_check env.c cn (LENGTH es) ∧ evaluate_list ck env s (REVERSE es) (s', Rerr err)) ⇒ evaluate ck env s (Con cn es) (s', Rerr err)) -/
  | conErr {env : sem_env semanticPrimitives.v} {cn} {es} {err} {s : state φ} {s' : state φ} :
      do_con_check env.c cn (LENGTH es) →
      evaluate_list ck env s (REVERSE es) (s', Rerr err) →
      evaluate ck env s (Con cn es) (s', Rerr err)
  /- HOL4: (! ck env n v s. (nsLookup env.v n = SOME v) ⇒ evaluate ck env s (Var n) (s, Rval v)) -/
  | varFound {env : sem_env semanticPrimitives.v} {n} {v} {s : state φ} :
      nsLookup env.v n = some v →
      evaluate ck env s (Var n) (s, Rval v)
  /- HOL4: (! ck env n s. (nsLookup env.v n = NONE) ⇒ evaluate ck env s (Var n) (s, Rerr (Rabort Rtype_error))) -/
  | varMissing {env : sem_env semanticPrimitives.v} {n} {s : state φ} :
      nsLookup env.v n = none →
      evaluate ck env s (Var n) (s, Rerr (Rabort Rtype_error))
  /- HOL4: (! ck env n e s. T ⇒ evaluate ck env s (Fun n e) (s, Rval (Closure env n e))) -/
  | fn {env : sem_env semanticPrimitives.v} {n} {e} {s : state φ} :
      evaluate ck env s (Fun n e) (s, Rval (Closure env n e))
  /- HOL4: (! ck env es vs env' e bv s1 s2. (evaluate_list ck env s1 (REVERSE es) (s2, Rval vs) ∧ (do_opapp (REVERSE vs) = SOME (env', e)) ∧ (ck ⇒ ~ (s2.clock =(( 0 : num)))) ∧ (op = Opapp) ∧ evaluate ck env' (if ck then ( s2 with<| clock := (s2.clock -( 1 : num)) |>) else s2) e bv) ⇒ evaluate ck env s1 (App op es) bv) -/
  | appCall {env : sem_env semanticPrimitives.v} {es} {vs} {env'} {e} {bv} {s1 : state φ} {s2 : state φ} {op} :
      evaluate_list ck env s1 (REVERSE es) (s2, Rval vs) →
      do_opapp (REVERSE vs) = some (env', e) →
      (ck → ¬ (s2.clock =(( 0 : Nat)))) →
      op = Opapp →
      evaluate ck env' (if ck then ( {s2 with clock := (s2.clock -( 1 : Nat))}) else s2) e bv →
      evaluate ck env s1 (App op es) bv
  /- HOL4: (! ck env es vs env' e s1 s2. (evaluate_list ck env s1 (REVERSE es) (s2, Rval vs) ∧ (do_opapp (REVERSE vs) = SOME (env', e)) ∧ (s2.clock =( 0 : num)) ∧ (op = Opapp) ∧ ck) ⇒ evaluate ck env s1 (App op es) (s2, Rerr (Rabort Rtimeout_error))) -/
  | appTimeout {env : sem_env semanticPrimitives.v} {es} {vs} {env'} {e} {s1 : state φ} {s2 : state φ} {op} :
      evaluate_list ck env s1 (REVERSE es) (s2, Rval vs) →
      do_opapp (REVERSE vs) = some (env', e) →
      s2.clock =( 0 : Nat) →
      op = Opapp →
      ck →
      evaluate ck env s1 (App op es) (s2, Rerr (Rabort Rtimeout_error))
  /- HOL4: (! ck env es vs s1 s2. (evaluate_list ck env s1 (REVERSE es) (s2, Rval vs) ∧ (do_opapp (REVERSE vs) = NONE)) ∧ (op = Opapp) ⇒ evaluate ck env s1 (App op es) (s2, Rerr (Rabort Rtype_error))) -/
  | appBadCall {env : sem_env semanticPrimitives.v} {es} {vs} {s1 : state φ} {s2 : state φ} {op} :
      evaluate_list ck env s1 (REVERSE es) (s2, Rval vs) →
      do_opapp (REVERSE vs) = none →
      op = Opapp →
      evaluate ck env s1 (App op es) (s2, Rerr (Rabort Rtype_error))
  /- HOL4: (! ck env op es vs res s1 s2 refs' ffi'. (evaluate_list ck env s1 (REVERSE es) (s2, Rval vs) ∧ (do_app (s2.refs,s2.ffi) op (REVERSE vs) = SOME ((refs',ffi'), res)) ∧ op ≠ Opapp ∧ op ≠ ThunkOp ForceThunk ∧ op ≠ PtrEq ∧ op ≠ Eval) ⇒ evaluate ck env s1 (App op es) (( s2 with<| refs := refs'; ffi :=ffi' |>), res)) -/
  | appPrimitive {env : sem_env semanticPrimitives.v} {op} {es} {vs} {res} {s1 : state φ} {s2 : state φ} {refs'} {ffi'} :
      evaluate_list ck env s1 (REVERSE es) (s2, Rval vs) →
      do_app (s2.refs, s2.ffi) op (REVERSE vs) = some ((refs', ffi'), res) →
      op ≠ Opapp →
      op ≠ ThunkOp ForceThunk →
      op ≠ PtrEq →
      op ≠ Eval →
      evaluate ck env s1 (App op es) (( {s2 with refs := refs', ffi := ffi'}), res)
  /- HOL4: (∀ck env op es vs s1 s2. evaluate_list ck env s1 (REVERSE es) (s2, Rval vs) ∧ op = ThunkOp ForceThunk ∧ dest_thunk (REVERSE vs) s2.refs = BadRef ⇒ evaluate ck env s1 (App op es) (s2, Rerr (Rabort Rtype_error))) -/
  | forceBadRef {env : sem_env semanticPrimitives.v} {op} {es} {vs} {s1 : state φ} {s2 : state φ} :
      evaluate_list ck env s1 (REVERSE es) (s2, Rval vs) →
      op = ThunkOp ForceThunk →
      dest_thunk (REVERSE vs) s2.refs = BadRef →
      evaluate ck env s1 (App op es) (s2, Rerr (Rabort Rtype_error))
  /- HOL4: (∀ck env op es vs s1 s2. evaluate_list ck env s1 (REVERSE es) (s2, Rval vs) ∧ op = ThunkOp ForceThunk ∧ dest_thunk (REVERSE vs) s2.refs = NotThunk ⇒ evaluate ck env s1 (App op es) (s2, Rerr (Rabort Rtype_error))) -/
  | forceNotThunk {env : sem_env semanticPrimitives.v} {op} {es} {vs} {s1 : state φ} {s2 : state φ} :
      evaluate_list ck env s1 (REVERSE es) (s2, Rval vs) →
      op = ThunkOp ForceThunk →
      dest_thunk (REVERSE vs) s2.refs = NotThunk →
      evaluate ck env s1 (App op es) (s2, Rerr (Rabort Rtype_error))
  /- HOL4: (∀ck env op es vs s1 s2 f. evaluate_list ck env s1 (REVERSE es) (s2, Rval vs) ∧ op = ThunkOp ForceThunk ∧ dest_thunk (REVERSE vs) s2.refs = IsThunk NotEvaluated f ∧ do_opapp [f; Conv NONE []] = NONE ⇒ evaluate ck env s1 (App op es) (s2, Rerr (Rabort Rtype_error))) -/
  | forceBadFunction {env : sem_env semanticPrimitives.v} {op} {es} {vs} {s1 : state φ} {s2 : state φ} {f} :
      evaluate_list ck env s1 (REVERSE es) (s2, Rval vs) →
      op = ThunkOp ForceThunk →
      dest_thunk (REVERSE vs) s2.refs = IsThunk NotEvaluated f →
      do_opapp [f, Conv none []] = none →
      evaluate ck env s1 (App op es) (s2, Rerr (Rabort Rtype_error))
  /- HOL4: (∀ck env op es vs v s1 s2. evaluate_list ck env s1 (REVERSE es) (s2, Rval vs) ∧ op = ThunkOp ForceThunk ∧ dest_thunk (REVERSE vs) s2.refs = IsThunk Evaluated v ⇒ evaluate ck env s1 (App op es) (s2, Rval v)) -/
  | forceEvaluated {env : sem_env semanticPrimitives.v} {op} {es} {vs} {v} {s1 : state φ} {s2 : state φ} :
      evaluate_list ck env s1 (REVERSE es) (s2, Rval vs) →
      op = ThunkOp ForceThunk →
      dest_thunk (REVERSE vs) s2.refs = IsThunk Evaluated v →
      evaluate ck env s1 (App op es) (s2, Rval v)
  /- HOL4: (∀ck env op es vs s1 s2 f env_e. evaluate_list ck env s1 (REVERSE es) (s2, Rval vs) ∧ op = ThunkOp ForceThunk ∧ dest_thunk (REVERSE vs) s2.refs = IsThunk NotEvaluated f ∧ do_opapp [f; Conv NONE []] = SOME env_e ∧ ck ∧ s2.clock = 0 ⇒ evaluate ck env s1 (App op es) (s2, Rerr (Rabort Rtimeout_error))) -/
  | forceTimeout {env : sem_env semanticPrimitives.v} {op} {es} {vs} {s1 : state φ} {s2 : state φ} {f} {env_e} :
      evaluate_list ck env s1 (REVERSE es) (s2, Rval vs) →
      op = ThunkOp ForceThunk →
      dest_thunk (REVERSE vs) s2.refs = IsThunk NotEvaluated f →
      do_opapp [f, Conv none []] = some env_e →
      ck →
      s2.clock = 0 →
      evaluate ck env s1 (App op es) (s2, Rerr (Rabort Rtimeout_error))
  /- HOL4: (∀ck env op es vs s1 s2 f env' e s3 err. evaluate_list ck env s1 (REVERSE es) (s2, Rval vs) ∧ op = ThunkOp ForceThunk ∧ dest_thunk (REVERSE vs) s2.refs = IsThunk NotEvaluated f ∧ do_opapp [f; Conv NONE []] = SOME (env', e) ∧ (ck ⇒ s2.clock ≠ 0) ∧ evaluate ck env' (if ck then (s2 with clock := s2.clock - 1) else s2) e (s3, Rerr err) ⇒ evaluate ck env s1 (App op es) (s3, Rerr err)) -/
  | forceErr {env : sem_env semanticPrimitives.v} {op} {es} {vs} {s1 : state φ} {s2 : state φ} {f} {env'} {e} {s3 : state φ} {err} :
      evaluate_list ck env s1 (REVERSE es) (s2, Rval vs) →
      op = ThunkOp ForceThunk →
      dest_thunk (REVERSE vs) s2.refs = IsThunk NotEvaluated f →
      do_opapp [f, Conv none []] = some (env', e) →
      (ck → s2.clock ≠ 0) →
      evaluate ck env' (if ck then ({s2 with clock := s2.clock - 1}) else s2) e (s3, Rerr err) →
      evaluate ck env s1 (App op es) (s3, Rerr err)
  /- HOL4: (∀ck env op es vs s1 s2 f env' e s3 vs2. evaluate_list ck env s1 (REVERSE es) (s2, Rval vs) ∧ op = ThunkOp ForceThunk ∧ dest_thunk (REVERSE vs) s2.refs = IsThunk NotEvaluated f ∧ do_opapp [f; Conv NONE []] = SOME (env', e) ∧ (ck ⇒ s2.clock ≠ 0) ∧ evaluate ck env' (if ck then (s2 with clock := s2.clock - 1) else s2) e (s3, Rval vs2) ∧ update_thunk (REVERSE vs) s3.refs [vs2] = NONE ⇒ evaluate ck env s1 (App op es) (s3, Rerr (Rabort Rtype_error))) -/
  | forceBadUpdate {env : sem_env semanticPrimitives.v} {op} {es} {vs} {s1 : state φ} {s2 : state φ} {f} {env'} {e} {s3 : state φ} {vs2} :
      evaluate_list ck env s1 (REVERSE es) (s2, Rval vs) →
      op = ThunkOp ForceThunk →
      dest_thunk (REVERSE vs) s2.refs = IsThunk NotEvaluated f →
      do_opapp [f, Conv none []] = some (env', e) →
      (ck → s2.clock ≠ 0) →
      evaluate ck env' (if ck then ({s2 with clock := s2.clock - 1}) else s2) e (s3, Rval vs2) →
      update_thunk (REVERSE vs) s3.refs [vs2] = none →
      evaluate ck env s1 (App op es) (s3, Rerr (Rabort Rtype_error))
  /- HOL4: (∀ck env op es vs s1 s2 f env' e s3 vs2 refs. evaluate_list ck env s1 (REVERSE es) (s2, Rval vs) ∧ op = ThunkOp ForceThunk ∧ dest_thunk (REVERSE vs) s2.refs = IsThunk NotEvaluated f ∧ do_opapp [f; Conv NONE []] = SOME (env', e) ∧ (ck ⇒ s2.clock ≠ 0) ∧ evaluate ck env' (if ck then (s2 with clock := s2.clock - 1) else s2) e (s3, Rval vs2) ∧ update_thunk (REVERSE vs) s3.refs [vs2] = SOME refs ⇒ evaluate ck env s1 (App op es) (s3 with refs := refs, Rval vs2)) -/
  | forceValue {env : sem_env semanticPrimitives.v} {op} {es} {vs} {s1 : state φ} {s2 : state φ} {f} {env'} {e} {s3 : state φ} {vs2} {refs} :
      evaluate_list ck env s1 (REVERSE es) (s2, Rval vs) →
      op = ThunkOp ForceThunk →
      dest_thunk (REVERSE vs) s2.refs = IsThunk NotEvaluated f →
      do_opapp [f, Conv none []] = some (env', e) →
      (ck → s2.clock ≠ 0) →
      evaluate ck env' (if ck then ({s2 with clock := s2.clock - 1}) else s2) e (s3, Rval vs2) →
      update_thunk (REVERSE vs) s3.refs [vs2] = some refs →
      evaluate ck env s1 (App op es) ({s3 with refs := refs}, Rval vs2)
  /- HOL4: (! ck env op es vs s1 s2. evaluate_list ck env s1 (REVERSE es) (s2, Rval vs) ∧ do_app (s2.refs,s2.ffi) op (REVERSE vs) = NONE ∧ op ≠ Opapp ∧ op ≠ ThunkOp ForceThunk ∧ op ≠ PtrEq ⇒ evaluate ck env s1 (App op es) (s2, Rerr (Rabort Rtype_error))) -/
  | appFailure {env : sem_env semanticPrimitives.v} {op} {es} {vs} {s1 : state φ} {s2 : state φ} :
      evaluate_list ck env s1 (REVERSE es) (s2, Rval vs) →
      do_app (s2.refs, s2.ffi) op (REVERSE vs) = none →
      op ≠ Opapp →
      op ≠ ThunkOp ForceThunk →
      op ≠ PtrEq →
      evaluate ck env s1 (App op es) (s2, Rerr (Rabort Rtype_error))
  /- HOL4: (∀ck env op es vs v1 v2 b s1 s2. evaluate_list ck env s1 (REVERSE es) (s2, Rval vs) ∧ op = PtrEq ∧ REVERSE vs = [v1; v2] ∧ do_eq v1 v2 = Eq_val b ⇒ evaluate ck env s1 (App op es) (s2 with ptr_eq_oracle := (0 =+ shift_seq 1 (s2.ptr_eq_oracle 0)) s2.ptr_eq_oracle, Rval (Boolv (b ∧ s2.ptr_eq_oracle 0 0)))) -/
  | ptrEq {env : sem_env semanticPrimitives.v} {op} {es} {vs} {v1} {v2} {b} {s1 : state φ} {s2 : state φ} :
      evaluate_list ck env s1 (REVERSE es) (s2, Rval vs) →
      op = PtrEq →
      REVERSE vs = [v1, v2] →
      do_eq v1 v2 = Eq_val b →
      evaluate ck env s1 (App op es) ({s2 with ptr_eq_oracle := UPDATE 0 (shift_seq 1 (s2.ptr_eq_oracle 0)) s2.ptr_eq_oracle}, Rval (Boolv (b ∧ s2.ptr_eq_oracle 0 0)))
  /- HOL4: (∀ck env op es vs v1 v2 s1 s2. evaluate_list ck env s1 (REVERSE es) (s2, Rval vs) ∧ op = PtrEq ∧ REVERSE vs = [v1; v2] ∧ do_eq v1 v2 = Eq_type_error ⇒ evaluate ck env s1 (App op es) (s2, Rerr (Rabort Rtype_error))) -/
  | ptrEqBad {env : sem_env semanticPrimitives.v} {op} {es} {vs} {v1} {v2} {s1 : state φ} {s2 : state φ} :
      evaluate_list ck env s1 (REVERSE es) (s2, Rval vs) →
      op = PtrEq →
      REVERSE vs = [v1, v2] →
      do_eq v1 v2 = Eq_type_error →
      evaluate ck env s1 (App op es) (s2, Rerr (Rabort Rtype_error))
  /- HOL4: (∀ck env op es vs s1 s2. evaluate_list ck env s1 (REVERSE es) (s2, Rval vs) ∧ op = PtrEq ∧ LENGTH vs ≠ 2 ⇒ evaluate ck env s1 (App op es) (s2, Rerr (Rabort Rtype_error))) -/
  | ptrEqArity {env : sem_env semanticPrimitives.v} {op} {es} {vs} {s1 : state φ} {s2 : state φ} :
      evaluate_list ck env s1 (REVERSE es) (s2, Rval vs) →
      op = PtrEq →
      LENGTH vs ≠ 2 →
      evaluate ck env s1 (App op es) (s2, Rerr (Rabort Rtype_error))
  /- HOL4: (! ck env op es err s1 s2. (evaluate_list ck env s1 (REVERSE es) (s2, Rerr err)) ⇒ evaluate ck env s1 (App op es) (s2, Rerr err)) -/
  | appArgErr {env : sem_env semanticPrimitives.v} {op} {es} {err} {s1 : state φ} {s2 : state φ} :
      evaluate_list ck env s1 (REVERSE es) (s2, Rerr err) →
      evaluate ck env s1 (App op es) (s2, Rerr err)
  /- HOL4: (! ck env op e1 e2 v e' bv s1 s2. (evaluate ck env s1 e1 (s2, Rval v) ∧ (do_log op v e2 = SOME (Exp e')) ∧ evaluate ck env s2 e' bv) ⇒ evaluate ck env s1 (Log op e1 e2) bv) -/
  | logExp {env : sem_env semanticPrimitives.v} {op} {e1} {e2} {v} {e'} {bv} {s1 : state φ} {s2 : state φ} :
      evaluate ck env s1 e1 (s2, Rval v) →
      do_log op v e2 = some (Exp e') →
      evaluate ck env s2 e' bv →
      evaluate ck env s1 (Log op e1 e2) bv
  /- HOL4: (! ck env op e1 e2 v bv s1 s2. (evaluate ck env s1 e1 (s2, Rval v) ∧ (do_log op v e2 = SOME (Val bv))) ⇒ evaluate ck env s1 (Log op e1 e2) (s2, Rval bv)) -/
  | logVal {env : sem_env semanticPrimitives.v} {op} {e1} {e2} {v} {bv} {s1 : state φ} {s2 : state φ} :
      evaluate ck env s1 e1 (s2, Rval v) →
      do_log op v e2 = some (Val bv) →
      evaluate ck env s1 (Log op e1 e2) (s2, Rval bv)
  /- HOL4: (! ck env op e1 e2 v s1 s2. (evaluate ck env s1 e1 (s2, Rval v) ∧ (do_log op v e2 = NONE)) ⇒ evaluate ck env s1 (Log op e1 e2) (s2, Rerr (Rabort Rtype_error))) -/
  | logBad {env : sem_env semanticPrimitives.v} {op} {e1} {e2} {v} {s1 : state φ} {s2 : state φ} :
      evaluate ck env s1 e1 (s2, Rval v) →
      do_log op v e2 = none →
      evaluate ck env s1 (Log op e1 e2) (s2, Rerr (Rabort Rtype_error))
  /- HOL4: (! ck env op e1 e2 err s s'. (evaluate ck env s e1 (s', Rerr err)) ⇒ evaluate ck env s (Log op e1 e2) (s', Rerr err)) -/
  | logErr {env : sem_env semanticPrimitives.v} {op} {e1} {e2} {err} {s : state φ} {s' : state φ} :
      evaluate ck env s e1 (s', Rerr err) →
      evaluate ck env s (Log op e1 e2) (s', Rerr err)
  /- HOL4: (! ck env e1 e2 e3 v e' bv s1 s2. (evaluate ck env s1 e1 (s2, Rval v) ∧ (do_if v e2 e3 = SOME e') ∧ evaluate ck env s2 e' bv) ⇒ evaluate ck env s1 (If e1 e2 e3) bv) -/
  | ifVal {env : sem_env semanticPrimitives.v} {e1} {e2} {e3} {v} {e'} {bv} {s1 : state φ} {s2 : state φ} :
      evaluate ck env s1 e1 (s2, Rval v) →
      do_if v e2 e3 = some e' →
      evaluate ck env s2 e' bv →
      evaluate ck env s1 (If e1 e2 e3) bv
  /- HOL4: (! ck env e1 e2 e3 v s1 s2. (evaluate ck env s1 e1 (s2, Rval v) ∧ (do_if v e2 e3 = NONE)) ⇒ evaluate ck env s1 (If e1 e2 e3) (s2, Rerr (Rabort Rtype_error))) -/
  | ifBad {env : sem_env semanticPrimitives.v} {e1} {e2} {e3} {v} {s1 : state φ} {s2 : state φ} :
      evaluate ck env s1 e1 (s2, Rval v) →
      do_if v e2 e3 = none →
      evaluate ck env s1 (If e1 e2 e3) (s2, Rerr (Rabort Rtype_error))
  /- HOL4: (! ck env e1 e2 e3 err s s'. (evaluate ck env s e1 (s', Rerr err)) ⇒ evaluate ck env s (If e1 e2 e3) (s', Rerr err)) -/
  | ifErr {env : sem_env semanticPrimitives.v} {e1} {e2} {e3} {err} {s : state φ} {s' : state φ} :
      evaluate ck env s e1 (s', Rerr err) →
      evaluate ck env s (If e1 e2 e3) (s', Rerr err)
  /- HOL4: (! ck env e pes v bv s1 s2. (evaluate ck env s1 e (s2, Rval v) ∧ evaluate_match ck env s2 v pes bind_exn_v bv ∧ can_pmatch_all env.c s2.refs (MAP FST pes) v) ⇒ evaluate ck env s1 (Mat e pes) bv) -/
  | matVal {env : sem_env semanticPrimitives.v} {e} {pes} {v} {bv} {s1 : state φ} {s2 : state φ} :
      evaluate ck env s1 e (s2, Rval v) →
      evaluate_match ck env s2 v pes bind_exn_v bv →
      can_pmatch_all env.c s2.refs (MAP Prod.fst pes) v →
      evaluate ck env s1 (Mat e pes) bv
  /- HOL4: (! ck env e pes err s s'. (evaluate ck env s e (s', Rerr err)) ⇒ evaluate ck env s (Mat e pes) (s', Rerr err)) -/
  | matErr {env : sem_env semanticPrimitives.v} {e} {pes} {err} {s : state φ} {s' : state φ} :
      evaluate ck env s e (s', Rerr err) →
      evaluate ck env s (Mat e pes) (s', Rerr err)
  /- HOL4: (! ck env e pes v s1 s2. (evaluate ck env s1 e (s2, Rval v) ∧ ~ (can_pmatch_all env.c s2.refs (MAP FST pes) v)) ⇒ evaluate ck env s1 (Mat e pes) (s2, Rerr (Rabort Rtype_error))) -/
  | matBad {env : sem_env semanticPrimitives.v} {e} {pes} {v} {s1 : state φ} {s2 : state φ} :
      evaluate ck env s1 e (s2, Rval v) →
      ¬ (can_pmatch_all env.c s2.refs (MAP Prod.fst pes) v) →
      evaluate ck env s1 (Mat e pes) (s2, Rerr (Rabort Rtype_error))
  /- HOL4: (! ck env n e1 e2 v bv s1 s2. (evaluate ck env s1 e1 (s2, Rval v) ∧ evaluate ck ( env with<| v := (nsOptBind n v env.v) |>) s2 e2 bv) ⇒ evaluate ck env s1 (Let n e1 e2) bv) -/
  | letVal {env : sem_env semanticPrimitives.v} {n} {e1} {e2} {v} {bv} {s1 : state φ} {s2 : state φ} :
      evaluate ck env s1 e1 (s2, Rval v) →
      evaluate ck ( {env with v := (nsOptBind n v env.v)}) s2 e2 bv →
      evaluate ck env s1 (Let n e1 e2) bv
  /- HOL4: (! ck env n e1 e2 err s s'. (evaluate ck env s e1 (s', Rerr err)) ⇒ evaluate ck env s (Let n e1 e2) (s', Rerr err)) -/
  | letErr {env : sem_env semanticPrimitives.v} {n} {e1} {e2} {err} {s : state φ} {s' : state φ} :
      evaluate ck env s e1 (s', Rerr err) →
      evaluate ck env s (Let n e1 e2) (s', Rerr err)
  /- HOL4: (! ck env funs e bv s. (ALL_DISTINCT (MAP (\ (x,y,z) . x) funs) ∧ evaluate ck ( env with<| v := (build_rec_env funs env env.v) |>) s e bv) ⇒ evaluate ck env s (Letrec funs e) bv) -/
  | letrec {env : sem_env semanticPrimitives.v} {funs} {e} {bv} {s : state φ} :
      ALL_DISTINCT (MAP (fun (x, _, _) => x) funs) →
      evaluate ck ( {env with v := (build_rec_env funs env env.v)}) s e bv →
      evaluate ck env s (Letrec funs e) bv
  /- HOL4: (! ck env funs e s. (~ (ALL_DISTINCT (MAP (\ (x,y,z) . x) funs))) ⇒ evaluate ck env s (Letrec funs e) (s, Rerr (Rabort Rtype_error))) -/
  | letrecBad {env : sem_env semanticPrimitives.v} {funs} {e} {s : state φ} :
      ¬ (ALL_DISTINCT (MAP (fun (x, _, _) => x) funs)) →
      evaluate ck env s (Letrec funs e) (s, Rerr (Rabort Rtype_error))
  /- HOL4: (! ck env e t s bv. (evaluate ck env s e bv) ⇒ evaluate ck env s (Tannot e t) bv) -/
  | tannot {env : sem_env semanticPrimitives.v} {e} {t} {s : state φ} {bv} :
      evaluate ck env s e bv →
      evaluate ck env s (Tannot e t) bv
  /- HOL4: (! ck env e l s bv. (evaluate ck env s e bv) ⇒ evaluate ck env s (Lannot e l) bv) -/
  | lannot {env : sem_env semanticPrimitives.v} {e} {l} {s : state φ} {bv} :
      evaluate ck env s e bv →
      evaluate ck env s (Lannot e l) bv
  /- HOL4: (! ck env path e opened s bv. (open_dec_env path env = SOME opened ∧ evaluate ck (extend_dec_env opened env) s e bv) ⇒ evaluate ck env s (Open path e) bv) -/
  | opened {env : sem_env semanticPrimitives.v} {path} {e} {opened} {s : state φ} {bv} :
      open_dec_env path env = some opened →
      evaluate ck (extend_dec_env opened env) s e bv →
      evaluate ck env s (Open path e) bv
  /- HOL4: (! ck env path e s. open_dec_env path env = NONE ⇒ evaluate ck env s (Open path e) (s, Rerr (Rabort Rtype_error))) -/
  | openBad {env : sem_env semanticPrimitives.v} {path} {e} {s : state φ} :
      open_dec_env path env = none →
      evaluate ck env s (Open path e) (s, Rerr (Rabort Rtype_error))
  /- HOL4: (! ck env e sa v s1 s2. (evaluate ck env s1 e (s2, Rval v) ∧ check_shape env.c sa v) ⇒ evaluate ck env s1 (Assert e sa) (s2, Rval v)) -/
  | assertVal {env : sem_env semanticPrimitives.v} {e} {sa} {v} {s1 : state φ} {s2 : state φ} :
      evaluate ck env s1 e (s2, Rval v) →
      check_shape env.c sa v →
      evaluate ck env s1 (Assert e sa) (s2, Rval v)
  /- HOL4: (! ck env e sa v s1 s2. (evaluate ck env s1 e (s2, Rval v) ∧ ~ (check_shape env.c sa v)) ⇒ evaluate ck env s1 (Assert e sa) (s2, Rerr (Rabort Rtype_error))) -/
  | assertBad {env : sem_env semanticPrimitives.v} {e} {sa} {v} {s1 : state φ} {s2 : state φ} :
      evaluate ck env s1 e (s2, Rval v) →
      ¬ (check_shape env.c sa v) →
      evaluate ck env s1 (Assert e sa) (s2, Rerr (Rabort Rtype_error))
  /- HOL4: (! ck env e sa err s s'. (evaluate ck env s e (s', Rerr err)) ⇒ evaluate ck env s (Assert e sa) (s', Rerr err)) -/
  | assertErr {env : sem_env semanticPrimitives.v} {e} {sa} {err} {s : state φ} {s' : state φ} :
      evaluate ck env s e (s', Rerr err) →
      evaluate ck env s (Assert e sa) (s', Rerr err)

/- HOL4: (! ck env s. T ⇒ evaluate_list ck env s [] (s, Rval [])) -/
inductive evaluate_list {φ : Type} (ck : Prop) : sem_env v → state φ → List exp → state φ × result (List v) v → Prop where
  /- HOL4: (! ck env s. T ⇒ evaluate_list ck env s [] (s, Rval [])) -/
  | nil {env : sem_env semanticPrimitives.v} {s : state φ} :
      evaluate_list ck env s [] (s, Rval [])
  /- HOL4: (! ck env e es v vs s1 s2 s3. (evaluate ck env s1 e (s2, Rval v) ∧ evaluate_list ck env s2 es (s3, Rval vs)) ⇒ evaluate_list ck env s1 (e::es) (s3, Rval (v::vs))) -/
  | cons {env : sem_env semanticPrimitives.v} {e} {es} {v} {vs} {s1 : state φ} {s2 : state φ} {s3 : state φ} :
      evaluate ck env s1 e (s2, Rval v) →
      evaluate_list ck env s2 es (s3, Rval vs) →
      evaluate_list ck env s1 (e :: es) (s3, Rval (v :: vs))
  /- HOL4: (! ck env e es err s s'. (evaluate ck env s e (s', Rerr err)) ⇒ evaluate_list ck env s (e::es) (s', Rerr err)) -/
  | headError {env : sem_env semanticPrimitives.v} {e} {es} {err} {s : state φ} {s' : state φ} :
      evaluate ck env s e (s', Rerr err) →
      evaluate_list ck env s (e :: es) (s', Rerr err)
  /- HOL4: (! ck env e es v err s1 s2 s3. (evaluate ck env s1 e (s2, Rval v) ∧ evaluate_list ck env s2 es (s3, Rerr err)) ⇒ evaluate_list ck env s1 (e::es) (s3, Rerr err)) -/
  | tailError {env : sem_env semanticPrimitives.v} {e} {es} {v} {err} {s1 : state φ} {s2 : state φ} {s3 : state φ} :
      evaluate ck env s1 e (s2, Rval v) →
      evaluate_list ck env s2 es (s3, Rerr err) →
      evaluate_list ck env s1 (e :: es) (s3, Rerr err)

/- HOL4: (! ck env v err_v s. T ⇒ evaluate_match ck env s v [] err_v (s, Rerr (Rraise err_v))) -/
inductive evaluate_match {φ : Type} (ck : Prop) : sem_env v → state φ → v → List (pat × exp) → v → state φ × result v v → Prop where
  /- HOL4: (! ck env v err_v s. T ⇒ evaluate_match ck env s v [] err_v (s, Rerr (Rraise err_v))) -/
  | nil {env : sem_env semanticPrimitives.v} {v} {err_v} {s : state φ} :
      evaluate_match ck env s v [] err_v (s, Rerr (Rraise err_v))
  /- HOL4: (! ck env env' v p pes e bv err_v s. (ALL_DISTINCT (pat_bindings p) ∧ (pmatch env.c s.refs p v [] = Match env') ∧ evaluate ck ( env with<| v := (nsAppend (alist_to_ns env') env.v) |>) s e bv) ⇒ evaluate_match ck env s v ((p,e)::pes) err_v bv) -/
  | matched {env : sem_env semanticPrimitives.v} {env'} {v} {p} {pes} {e} {bv} {err_v} {s : state φ} :
      ALL_DISTINCT (pat_bindings p) →
      pmatch env.c s.refs p v [] = Match env' →
      evaluate ck ( {env with v := (nsAppend (alist_to_ns env') env.v)}) s e bv →
      evaluate_match ck env s v ((p, e) :: pes) err_v bv
  /- HOL4: (! ck env v p e pes bv s err_v. (ALL_DISTINCT (pat_bindings p) ∧ (pmatch env.c s.refs p v [] = No_match) ∧ evaluate_match ck env s v pes err_v bv) ⇒ evaluate_match ck env s v ((p,e)::pes) err_v bv) -/
  | noMatch {env : sem_env semanticPrimitives.v} {v} {p} {e} {pes} {bv} {s : state φ} {err_v} :
      ALL_DISTINCT (pat_bindings p) →
      pmatch env.c s.refs p v [] = No_match →
      evaluate_match ck env s v pes err_v bv →
      evaluate_match ck env s v ((p, e) :: pes) err_v bv
  /- HOL4: (! ck env v p e pes s err_v. (pmatch env.c s.refs p v [] = Match_type_error) ⇒ evaluate_match ck env s v ((p,e)::pes) err_v (s, Rerr (Rabort Rtype_error))) -/
  | matchError {env : sem_env semanticPrimitives.v} {v} {p} {e} {pes} {s : state φ} {err_v} :
      pmatch env.c s.refs p v [] = Match_type_error →
      evaluate_match ck env s v ((p, e) :: pes) err_v (s, Rerr (Rabort Rtype_error))
  /- HOL4: (! ck env v p e pes s err_v. (~ (ALL_DISTINCT (pat_bindings p))) ⇒ evaluate_match ck env s v ((p,e)::pes) err_v (s, Rerr (Rabort Rtype_error))) -/
  | duplicate {env : sem_env semanticPrimitives.v} {v} {p} {e} {pes} {s : state φ} {err_v} :
      ¬ (ALL_DISTINCT (pat_bindings p)) →
      evaluate_match ck env s v ((p, e) :: pes) err_v (s, Rerr (Rabort Rtype_error))
end

mutual
/- HOL4: (! ck env p e v env' s1 s2 locs. (evaluate ck env s1 e (s2, Rval v) ∧ ALL_DISTINCT (pat_bindings p) ∧ check_exp_constructors env.c e ∧ (pmatch env.c s2.refs p v [] = Match env')) ⇒ evaluate_dec ck env s1 (Dlet locs p e) (s2, Rval <| v := (alist_to_ns env'); c := nsEmpty |>)) -/
inductive evaluate_dec {φ : Type} (ck : Prop) : sem_env v → state φ → dec → state φ × result (sem_env v) v → Prop where
  /- HOL4: (! ck env p e v env' s1 s2 locs. (evaluate ck env s1 e (s2, Rval v) ∧ ALL_DISTINCT (pat_bindings p) ∧ check_exp_constructors env.c e ∧ (pmatch env.c s2.refs p v [] = Match env')) ⇒ evaluate_dec ck env s1 (Dlet locs p e) (s2, Rval <| v := (alist_to_ns env'); c := nsEmpty |>)) -/
  | letVal {env : sem_env semanticPrimitives.v} {p} {e} {v} {env'} {s1 : state φ} {s2 : state φ} {locs} :
      evaluate ck env s1 e (s2, Rval v) →
      ALL_DISTINCT (pat_bindings p) →
      check_exp_constructors env.c e →
      pmatch env.c s2.refs p v [] = Match env' →
      evaluate_dec ck env s1 (Dlet locs p e) (s2, Rval {v := (alist_to_ns env'), c := nsEmpty})
  /- HOL4: (! ck env p e v s1 s2 locs. (evaluate ck env s1 e (s2, Rval v) ∧ ALL_DISTINCT (pat_bindings p) ∧ check_exp_constructors env.c e ∧ (pmatch env.c s2.refs p v [] = No_match)) ⇒ evaluate_dec ck env s1 (Dlet locs p e) (s2, Rerr (Rraise bind_exn_v))) -/
  | letNoMatch {env : sem_env semanticPrimitives.v} {p} {e} {v} {s1 : state φ} {s2 : state φ} {locs} :
      evaluate ck env s1 e (s2, Rval v) →
      ALL_DISTINCT (pat_bindings p) →
      check_exp_constructors env.c e →
      pmatch env.c s2.refs p v [] = No_match →
      evaluate_dec ck env s1 (Dlet locs p e) (s2, Rerr (Rraise bind_exn_v))
  /- HOL4: (! ck env p e v s1 s2 locs. (evaluate ck env s1 e (s2, Rval v) ∧ ALL_DISTINCT (pat_bindings p) ∧ check_exp_constructors env.c e ∧ (pmatch env.c s2.refs p v [] = Match_type_error)) ⇒ evaluate_dec ck env s1 (Dlet locs p e) (s2, Rerr (Rabort Rtype_error))) -/
  | letTypeError {env : sem_env semanticPrimitives.v} {p} {e} {v} {s1 : state φ} {s2 : state φ} {locs} :
      evaluate ck env s1 e (s2, Rval v) →
      ALL_DISTINCT (pat_bindings p) →
      check_exp_constructors env.c e →
      pmatch env.c s2.refs p v [] = Match_type_error →
      evaluate_dec ck env s1 (Dlet locs p e) (s2, Rerr (Rabort Rtype_error))
  /- HOL4: (! ck env p e s locs. (~ (ALL_DISTINCT (pat_bindings p) ∧ check_exp_constructors env.c e)) ⇒ evaluate_dec ck env s (Dlet locs p e) (s, Rerr (Rabort Rtype_error))) -/
  | letBad {env : sem_env semanticPrimitives.v} {p} {e} {s : state φ} {locs} :
      (¬ (ALL_DISTINCT (pat_bindings p) ∧ check_exp_constructors env.c e)) →
      evaluate_dec ck env s (Dlet locs p e) (s, Rerr (Rabort Rtype_error))
  /- HOL4: (! ck env p e err s s' locs. (evaluate ck env s e (s', Rerr err) ∧ ALL_DISTINCT (pat_bindings p) ∧ check_exp_constructors env.c e) ⇒ evaluate_dec ck env s (Dlet locs p e) (s', Rerr err)) -/
  | letErr {env : sem_env semanticPrimitives.v} {p} {e} {err} {s : state φ} {s' : state φ} {locs} :
      evaluate ck env s e (s', Rerr err) →
      ALL_DISTINCT (pat_bindings p) →
      check_exp_constructors env.c e →
      evaluate_dec ck env s (Dlet locs p e) (s', Rerr err)
  /- HOL4: (! ck env funs s locs. (ALL_DISTINCT (MAP (\ (x,y,z) . x) funs) ∧ EVERY (λ(f,n,e). check_exp_constructors env.c e) funs) ⇒ evaluate_dec ck env s (Dletrec locs funs) (s, Rval <| v := (build_rec_env funs env nsEmpty); c := nsEmpty |>)) -/
  | letrec {env : sem_env semanticPrimitives.v} {funs} {s : state φ} {locs} :
      ALL_DISTINCT (MAP (fun (x, _, _) => x) funs) →
      EVERY (fun (_, _, e) => check_exp_constructors env.c e) funs →
      evaluate_dec ck env s (Dletrec locs funs) (s, Rval {v := (build_rec_env funs env nsEmpty), c := nsEmpty})
  /- HOL4: (! ck env funs s locs. (~ (ALL_DISTINCT (MAP (\ (x,y,z) . x) funs) ∧ EVERY (λ(f,n,e). check_exp_constructors env.c e) funs)) ⇒ evaluate_dec ck env s (Dletrec locs funs) (s, Rerr (Rabort Rtype_error))) -/
  | letrecBad {env : sem_env semanticPrimitives.v} {funs} {s : state φ} {locs} :
      (¬ (ALL_DISTINCT (MAP (fun (x, _, _) => x) funs) ∧ EVERY (fun (_, _, e) => check_exp_constructors env.c e) funs)) →
      evaluate_dec ck env s (Dletrec locs funs) (s, Rerr (Rabort Rtype_error))
  /- HOL4: (! ck env tds s locs. (EVERY check_dup_ctors tds) ⇒ evaluate_dec ck env s (Dtype locs tds) (( s with<| next_type_stamp := (s.next_type_stamp + LENGTH tds) |>), Rval <| v := nsEmpty; c := (build_tdefs s.next_type_stamp tds) |>)) -/
  | typeDecl {env : sem_env semanticPrimitives.v} {tds} {s : state φ} {locs} :
      EVERY check_dup_ctors tds →
      evaluate_dec ck env s (Dtype locs tds) (( {s with next_type_stamp := (s.next_type_stamp + LENGTH tds)}), Rval {v := nsEmpty, c := (build_tdefs s.next_type_stamp tds)})
  /- HOL4: (! ck env tds s locs. (~ (EVERY check_dup_ctors tds)) ⇒ evaluate_dec ck env s (Dtype locs tds) (s, Rerr (Rabort Rtype_error))) -/
  | typeBad {env : sem_env semanticPrimitives.v} {tds} {s : state φ} {locs} :
      ¬ (EVERY check_dup_ctors tds) →
      evaluate_dec ck env s (Dtype locs tds) (s, Rerr (Rabort Rtype_error))
  /- HOL4: (! ck env st x es' n. (declare_env st.eval_state env = SOME (x, es')) ⇒ evaluate_dec ck env st (Denv n) (( st with<| eval_state := es' |>), Rval <| v := (nsSing n x) ; c := nsEmpty |>)) -/
  | envDecl {env : sem_env semanticPrimitives.v} {st : state φ} {x} {es'} {n} :
      declare_env st.eval_state env = some (x, es') →
      evaluate_dec ck env st (Denv n) (( {st with eval_state := es'}), Rval {v := (nsSing n x) , c := nsEmpty})
  /- HOL4: (! ck env st n. (declare_env st.eval_state env = NONE) ⇒ evaluate_dec ck env st (Denv n) (st, Rerr (Rabort Rtype_error))) -/
  | envBad {env : sem_env semanticPrimitives.v} {st : state φ} {n} :
      declare_env st.eval_state env = none →
      evaluate_dec ck env st (Denv n) (st, Rerr (Rabort Rtype_error))
  /- HOL4: (! ck env tvs tn t s locs. T ⇒ evaluate_dec ck env s (Dtabbrev locs tvs tn t) (s, Rval <| v := nsEmpty; c := nsEmpty |>)) -/
  | typeAbbrev {env : sem_env semanticPrimitives.v} {tvs} {tn} {t} {s : state φ} {locs} :
      evaluate_dec ck env s (Dtabbrev locs tvs tn t) (s, Rval {v := nsEmpty, c := nsEmpty})
  /- HOL4: (! ck env cn ts s locs. T ⇒ evaluate_dec ck env s (Dexn locs cn ts) (( s with<| next_exn_stamp := (s.next_exn_stamp +( 1 : num)) |>), Rval <| v := nsEmpty; c := (nsSing cn (LENGTH ts, ExnStamp s.next_exn_stamp)) |>)) -/
  | exn {env : sem_env semanticPrimitives.v} {cn} {ts} {s : state φ} {locs} :
      evaluate_dec ck env s (Dexn locs cn ts) (( {s with next_exn_stamp := (s.next_exn_stamp +( 1 : Nat))}), Rval {v := nsEmpty, c := (nsSing cn (LENGTH ts, ExnStamp s.next_exn_stamp))})
  /- HOL4: (! ck env locs path opened s. (open_dec_env path env = SOME opened) ⇒ evaluate_dec ck env s (Dopen locs path) (s,Rval opened)) -/
  | opened {env : sem_env semanticPrimitives.v} {locs} {path} {opened} {s : state φ} :
      open_dec_env path env = some opened →
      evaluate_dec ck env s (Dopen locs path) (s, Rval opened)
  /- HOL4: (! ck env locs path s. (open_dec_env path env = NONE) ⇒ evaluate_dec ck env s (Dopen locs path) (s,Rerr (Rabort Rtype_error))) -/
  | openMissing {env : sem_env semanticPrimitives.v} {locs} {path} {s : state φ} :
      open_dec_env path env = none →
      evaluate_dec ck env s (Dopen locs path) (s, Rerr (Rabort Rtype_error))
  /- HOL4: (! ck s1 s2 env ds mn new_env. (evaluate_decs ck env s1 ds (s2, Rval new_env)) ⇒ evaluate_dec ck env s1 (Dmod mn ds) (s2, Rval <| v := (nsLift mn new_env.v); c := (nsLift mn new_env.c) |>)) -/
  | modVal {s1 : state φ} {s2 : state φ} {env : sem_env semanticPrimitives.v} {ds} {mn} {new_env} :
      evaluate_decs ck env s1 ds (s2, Rval new_env) →
      evaluate_dec ck env s1 (Dmod mn ds) (s2, Rval {v := (nsLift mn new_env.v), c := (nsLift mn new_env.c)})
  /- HOL4: (! ck s1 s2 env ds mn err. (evaluate_decs ck env s1 ds (s2, Rerr err)) ⇒ evaluate_dec ck env s1 (Dmod mn ds) (s2, Rerr err)) -/
  | modErr {s1 : state φ} {s2 : state φ} {env : sem_env semanticPrimitives.v} {ds} {mn} {err} :
      evaluate_decs ck env s1 ds (s2, Rerr err) →
      evaluate_dec ck env s1 (Dmod mn ds) (s2, Rerr err)
  /- HOL4: (! ck s1 s2 env lds ds new_env r. (evaluate_decs ck env s1 lds (s2, Rval new_env) ∧ evaluate_decs ck (extend_dec_env new_env env) s2 ds r) ⇒ evaluate_dec ck env s1 (Dlocal lds ds) r) -/
  | localVal {s1 : state φ} {s2 : state φ} {env : sem_env semanticPrimitives.v} {lds} {ds} {new_env} {r} :
      evaluate_decs ck env s1 lds (s2, Rval new_env) →
      evaluate_decs ck (extend_dec_env new_env env) s2 ds r →
      evaluate_dec ck env s1 (Dlocal lds ds) r
  /- HOL4: (! ck s1 s2 env lds ds err. (evaluate_decs ck env s1 lds (s2, Rerr err)) ⇒ evaluate_dec ck env s1 (Dlocal lds ds) (s2, Rerr err)) -/
  | localErr {s1 : state φ} {s2 : state φ} {env : sem_env semanticPrimitives.v} {lds} {ds} {err} :
      evaluate_decs ck env s1 lds (s2, Rerr err) →
      evaluate_dec ck env s1 (Dlocal lds ds) (s2, Rerr err)

/- HOL4: (! ck env s. T ⇒ evaluate_decs ck env s [] (s, Rval <| v := nsEmpty; c := nsEmpty |>)) -/
inductive evaluate_decs {φ : Type} (ck : Prop) : sem_env v → state φ → List dec → state φ × result (sem_env v) v → Prop where
  /- HOL4: (! ck env s. T ⇒ evaluate_decs ck env s [] (s, Rval <| v := nsEmpty; c := nsEmpty |>)) -/
  | nil {env : sem_env semanticPrimitives.v} {s : state φ} :
      evaluate_decs ck env s [] (s, Rval {v := nsEmpty, c := nsEmpty})
  /- HOL4: (! ck s1 s2 env d ds e. (evaluate_dec ck env s1 d (s2, Rerr e)) ⇒ evaluate_decs ck env s1 (d::ds) (s2, Rerr e)) -/
  | headError {s1 : state φ} {s2 : state φ} {env : sem_env semanticPrimitives.v} {d} {ds} {e} :
      evaluate_dec ck env s1 d (s2, Rerr e) →
      evaluate_decs ck env s1 (d :: ds) (s2, Rerr e)
  /- HOL4: (! ck s1 s2 s3 env d ds new_env r. (evaluate_dec ck env s1 d (s2, Rval new_env) ∧ evaluate_decs ck (extend_dec_env new_env env) s2 ds (s3, r)) ⇒ evaluate_decs ck env s1 (d::ds) (s3, combine_dec_result new_env r)) -/
  | cons {s1 : state φ} {s2 : state φ} {s3 : state φ} {env : sem_env semanticPrimitives.v} {d} {ds} {new_env} {r} :
      evaluate_dec ck env s1 d (s2, Rval new_env) →
      evaluate_decs ck (extend_dec_env new_env env) s2 ds (s3, r) →
      evaluate_decs ck env s1 (d :: ds) (s3, combine_dec_result new_env r)
end

mutual
/- HOL4: (! env st locs p e. (ALL_DISTINCT (pat_bindings p) ∧ check_exp_constructors env.c e ∧ smallStep.e_diverges env (st.refs, st.ffi, st.ptr_eq_oracle) e) ⇒ dec_diverges env st (Dlet locs p e)) -/
inductive dec_diverges {φ : Type} : sem_env v → state φ → dec → Prop where
  /- HOL4: (! env st locs p e. (ALL_DISTINCT (pat_bindings p) ∧ check_exp_constructors env.c e ∧ smallStep.e_diverges env (st.refs, st.ffi, st.ptr_eq_oracle) e) ⇒ dec_diverges env st (Dlet locs p e)) -/
  | letDecl {env : sem_env semanticPrimitives.v} {st : state φ} {locs} {p} {e} :
      ALL_DISTINCT (pat_bindings p) →
      check_exp_constructors env.c e →
      smallStep.e_diverges env (st.refs, st.ffi, st.ptr_eq_oracle) e →
      dec_diverges env st (Dlet locs p e)
  /- HOL4: (! st env ds mn. (decs_diverges env st ds) ⇒ dec_diverges env st (Dmod mn ds)) -/
  | modDecl {st : state φ} {env : sem_env semanticPrimitives.v} {ds} {mn} :
      decs_diverges env st ds →
      dec_diverges env st (Dmod mn ds)
  /- HOL4: (! st env lds ds st2 new_env. (evaluate_decs F env st lds (st2, Rval new_env) ∧ decs_diverges (extend_dec_env new_env env) st2 ds) ⇒ dec_diverges env st (Dlocal lds ds)) -/
  | localBody {st : state φ} {env : sem_env semanticPrimitives.v} {lds} {ds} {st2 : state φ} {new_env} :
      evaluate_decs False env st lds (st2, Rval new_env) →
      decs_diverges (extend_dec_env new_env env) st2 ds →
      dec_diverges env st (Dlocal lds ds)
  /- HOL4: (! st env lds ds. (decs_diverges env st lds) ⇒ dec_diverges env st (Dlocal lds ds)) -/
  | localDecls {st : state φ} {env : sem_env semanticPrimitives.v} {lds} {ds} :
      decs_diverges env st lds →
      dec_diverges env st (Dlocal lds ds)

/- HOL4: (! st env d ds. (dec_diverges env st d) ⇒ decs_diverges env st (d::ds)) -/
inductive decs_diverges {φ : Type} : sem_env v → state φ → List dec → Prop where
  /- HOL4: (! st env d ds. (dec_diverges env st d) ⇒ decs_diverges env st (d::ds)) -/
  | head {st : state φ} {env : sem_env semanticPrimitives.v} {d} {ds} :
      dec_diverges env st d →
      decs_diverges env st (d :: ds)
  /- HOL4: (! s1 s2 env d ds new_env. (evaluate_dec F env s1 d (s2, Rval new_env) ∧ decs_diverges (extend_dec_env new_env env) s2 ds) ⇒ decs_diverges env s1 (d::ds)) -/
  | tail {s1 : state φ} {s2 : state φ} {env : sem_env semanticPrimitives.v} {d} {ds} {new_env} :
      evaluate_dec False env s1 d (s2, Rval new_env) →
      decs_diverges (extend_dec_env new_env env) s2 ds →
      decs_diverges env s1 (d :: ds)
end

end bigStep
