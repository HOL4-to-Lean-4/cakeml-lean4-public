import CakeML.Semantics.AltSemantics.SmallStep
import CakeML.Semantics.AltSemantics.BigStep

noncomputable section
open Classical

namespace bigSmallInvariants
open HOL ast semanticPrimitives smallStep bigStep «namespace» misc

/- HOL4: Inductive evaluate_ctxt: -/
inductive evaluate_ctxt {φ : Type} : Prop → sem_env v → state φ → ctxt_frame → v → state φ × result v v → Prop where
  /- HOL4: (∀ck env s v. evaluate_ctxt ck env s (Craise ()) v (s,Rerr (Rraise v))) -/
  | raise {ck : Prop} {env : sem_env semanticPrimitives.v} {s : state φ} {v} :
      evaluate_ctxt ck env s (Craise ()) v (s, Rerr (Rraise v))
  /- HOL4: (∀ck env pes s v. evaluate_ctxt ck env s (Chandle () pes) v (s,Rval v)) -/
  | handle {ck : Prop} {env : sem_env semanticPrimitives.v} {pes} {s : state φ} {v} :
      evaluate_ctxt ck env s (Chandle () pes) v (s, Rval v)
  /- HOL4: (∀bv ck e env env' es op s1 s2 v vs1 vs2. evaluate_list ck env s1 es (s2,Rval vs2) ∧ do_opapp (REVERSE vs2 ++ [v] ++ vs1) = SOME (env',e) ∧ (ck ⇒ s2.clock ≠ 0) ∧ op = Opapp ∧ evaluate ck env' (if ck then s2 with clock := s2.clock − 1 else s2) e bv ⇒ evaluate_ctxt ck env s1 (Capp op vs1 () es) v bv) -/
  | appCall {bv} {ck : Prop} {e} {env : sem_env semanticPrimitives.v} {env' : sem_env semanticPrimitives.v} {es} {op} {s1 : state φ} {s2 : state φ} {v} {vs1} {vs2} :
      evaluate_list ck env s1 es (s2, Rval vs2) →
      do_opapp (REVERSE vs2 ++ [v] ++ vs1) = some (env', e) →
      (ck → s2.clock ≠ 0) →
      op = Opapp →
      evaluate ck env' (if ck then {s2 with clock := s2.clock - 1} else s2) e bv →
      evaluate_ctxt ck env s1 (Capp op vs1 () es) v bv
  /- HOL4: (∀e env env' es op s1 s2 v vs1 vs2. evaluate_list T env s1 es (s2,Rval vs2) ∧ do_opapp (REVERSE vs2 ++ [v] ++ vs1) = SOME (env',e) ∧ s2.clock = 0 ∧ op = Opapp ⇒ evaluate_ctxt T env s1 (Capp op vs1 () es) v (s2,Rerr (Rabort Rtimeout_error))) -/
  | appTimeout {e} {env : sem_env semanticPrimitives.v} {env' : sem_env semanticPrimitives.v} {es} {op} {s1 : state φ} {s2 : state φ} {v} {vs1} {vs2} :
      evaluate_list True env s1 es (s2, Rval vs2) →
      do_opapp (REVERSE vs2 ++ [v] ++ vs1) = some (env', e) →
      s2.clock = 0 →
      op = Opapp →
      evaluate_ctxt True env s1 (Capp op vs1 () es) v (s2, Rerr (Rabort Rtimeout_error))
  /- HOL4: (∀ck env es op s1 s2 v vs1 vs2. evaluate_list ck env s1 es (s2,Rval vs2) ∧ do_opapp (REVERSE vs2 ++ [v] ++ vs1) = NONE ∧ op = Opapp ⇒ evaluate_ctxt ck env s1 (Capp op vs1 () es) v (s2,Rerr (Rabort Rtype_error))) -/
  | appBadCall {ck : Prop} {env : sem_env semanticPrimitives.v} {es} {op} {s1 : state φ} {s2 : state φ} {v} {vs1} {vs2} :
      evaluate_list ck env s1 es (s2, Rval vs2) →
      do_opapp (REVERSE vs2 ++ [v] ++ vs1) = none →
      op = Opapp →
      evaluate_ctxt ck env s1 (Capp op vs1 () es) v (s2, Rerr (Rabort Rtype_error))
  /- HOL4: (∀ck env es new_ffi new_refs op res s1 s2 v vs1 vs2. (op ≠ Opapp ∧ op ≠ ThunkOp ForceThunk ∧ op ≠ PtrEq ∧ op ≠ Eval) ∧ evaluate_list ck env s1 es (s2,Rval vs2) ∧ do_app (s2.refs,s2.ffi) op (REVERSE vs2 ++ [v] ++ vs1) = SOME ((new_refs,new_ffi),res) ⇒ evaluate_ctxt ck env s1 (Capp op vs1 () es) v (s2 with <|ffi := new_ffi; refs := new_refs|>,res)) -/
  | appPrimitive {ck : Prop} {env : sem_env semanticPrimitives.v} {es} {new_ffi} {new_refs} {op} {res} {s1 : state φ} {s2 : state φ} {v} {vs1} {vs2} :
      (op ≠ Opapp ∧ op ≠ ThunkOp ForceThunk ∧ op ≠ PtrEq ∧ op ≠ Eval) →
      evaluate_list ck env s1 es (s2, Rval vs2) →
      do_app (s2.refs, s2.ffi) op (REVERSE vs2 ++ [v] ++ vs1) = some ((new_refs, new_ffi), res) →
      evaluate_ctxt ck env s1 (Capp op vs1 () es) v ({s2 with ffi := new_ffi, refs := new_refs}, res)
  /- HOL4: (∀ck env es f op s1 s2 v vs1 vs2. op = ThunkOp ForceThunk ∧ evaluate_list ck env s1 es (s2,Rval vs2) ∧ (dest_thunk (REVERSE vs2 ++ [v] ++ vs1) s2.refs = BadRef ∨ dest_thunk (REVERSE vs2 ++ [v] ++ vs1) s2.refs = NotThunk ∨ dest_thunk (REVERSE vs2 ++ [v] ++ vs1) s2.refs = IsThunk NotEvaluated f ∧ do_opapp [f; Conv NONE []] = NONE) ⇒ evaluate_ctxt ck env s1 (Capp op vs1 () es) v (s2,Rerr (Rabort Rtype_error))) -/
  | forceBad {ck : Prop} {env : sem_env semanticPrimitives.v} {es} {f} {op} {s1 : state φ} {s2 : state φ} {v} {vs1} {vs2} :
      op = ThunkOp ForceThunk →
      evaluate_list ck env s1 es (s2, Rval vs2) →
      (dest_thunk (REVERSE vs2 ++ [v] ++ vs1) s2.refs = BadRef ∨ dest_thunk (REVERSE vs2 ++ [v] ++ vs1) s2.refs = NotThunk ∨ dest_thunk (REVERSE vs2 ++ [v] ++ vs1) s2.refs = IsThunk NotEvaluated f ∧ do_opapp [f, Conv none []] = none) →
      evaluate_ctxt ck env s1 (Capp op vs1 () es) v (s2, Rerr (Rabort Rtype_error))
  /- HOL4: (∀ck env es op s1 s2 v v' vs1 vs2. op = ThunkOp ForceThunk ∧ evaluate_list ck env s1 es (s2,Rval vs2) ∧ dest_thunk (REVERSE vs2 ++ [v] ++ vs1) s2.refs = IsThunk Evaluated v' ⇒ evaluate_ctxt ck env s1 (Capp op vs1 () es) v (s2,Rval v')) -/
  | forceEvaluated {ck : Prop} {env : sem_env semanticPrimitives.v} {es} {op} {s1 : state φ} {s2 : state φ} {v} {v'} {vs1} {vs2} :
      op = ThunkOp ForceThunk →
      evaluate_list ck env s1 es (s2, Rval vs2) →
      dest_thunk (REVERSE vs2 ++ [v] ++ vs1) s2.refs = IsThunk Evaluated v' →
      evaluate_ctxt ck env s1 (Capp op vs1 () es) v (s2, Rval v')
  /- HOL4: (∀env env_e es f op s1 s2 v vs1 vs2. op = ThunkOp ForceThunk ∧ evaluate_list T env s1 es (s2,Rval vs2) ∧ dest_thunk (REVERSE vs2 ++ [v] ++ vs1) s2.refs = IsThunk NotEvaluated f ∧ do_opapp [f; Conv NONE []] = SOME env_e ∧ s2.clock = 0 ⇒ evaluate_ctxt T env s1 (Capp op vs1 () es) v (s2,Rerr (Rabort Rtimeout_error))) -/
  | forceTimeout {env : sem_env semanticPrimitives.v} {env_e} {es} {f} {op} {s1 : state φ} {s2 : state φ} {v} {vs1} {vs2} :
      op = ThunkOp ForceThunk →
      evaluate_list True env s1 es (s2, Rval vs2) →
      dest_thunk (REVERSE vs2 ++ [v] ++ vs1) s2.refs = IsThunk NotEvaluated f →
      do_opapp [f, Conv none []] = some env_e →
      s2.clock = 0 →
      evaluate_ctxt True env s1 (Capp op vs1 () es) v (s2, Rerr (Rabort Rtimeout_error))
  /- HOL4: (∀ck e env env' err es f op s1 s2 s3 v vs1 vs2. op = ThunkOp ForceThunk ∧ evaluate_list ck env s1 es (s2,Rval vs2) ∧ dest_thunk (REVERSE vs2 ++ [v] ++ vs1) s2.refs = IsThunk NotEvaluated f ∧ do_opapp [f; Conv NONE []] = SOME (env',e) ∧ (ck ⇒ s2.clock ≠ 0) ∧ evaluate ck env' (if ck then s2 with clock := s2.clock − 1 else s2) e (s3,Rerr err) ⇒ evaluate_ctxt ck env s1 (Capp op vs1 () es) v (s3,Rerr err)) -/
  | forceErr {ck : Prop} {e} {env : sem_env semanticPrimitives.v} {env' : sem_env semanticPrimitives.v} {err} {es} {f} {op} {s1 : state φ} {s2 : state φ} {s3 : state φ} {v} {vs1} {vs2} :
      op = ThunkOp ForceThunk →
      evaluate_list ck env s1 es (s2, Rval vs2) →
      dest_thunk (REVERSE vs2 ++ [v] ++ vs1) s2.refs = IsThunk NotEvaluated f →
      do_opapp [f, Conv none []] = some (env', e) →
      (ck → s2.clock ≠ 0) →
      evaluate ck env' (if ck then {s2 with clock := s2.clock - 1} else s2) e (s3, Rerr err) →
      evaluate_ctxt ck env s1 (Capp op vs1 () es) v (s3, Rerr err)
  /- HOL4: (∀ck e env env' es f op s1 s2 s3 v v' vs1 vs2. op = ThunkOp ForceThunk ∧ evaluate_list ck env s1 es (s2,Rval vs2) ∧ dest_thunk (REVERSE vs2 ++ [v] ++ vs1) s2.refs = IsThunk NotEvaluated f ∧ do_opapp [f; Conv NONE []] = SOME (env',e) ∧ (ck ⇒ s2.clock ≠ 0) ∧ evaluate ck env' (if ck then s2 with clock := s2.clock − 1 else s2) e (s3,Rval v') ∧ update_thunk (REVERSE vs2 ++ [v] ++ vs1) s3.refs [v'] = NONE ⇒ evaluate_ctxt ck env s1 (Capp op vs1 () es) v (s3,Rerr (Rabort Rtype_error))) -/
  | forceBadUpdate {ck : Prop} {e} {env : sem_env semanticPrimitives.v} {env' : sem_env semanticPrimitives.v} {es} {f} {op} {s1 : state φ} {s2 : state φ} {s3 : state φ} {v} {v'} {vs1} {vs2} :
      op = ThunkOp ForceThunk →
      evaluate_list ck env s1 es (s2, Rval vs2) →
      dest_thunk (REVERSE vs2 ++ [v] ++ vs1) s2.refs = IsThunk NotEvaluated f →
      do_opapp [f, Conv none []] = some (env', e) →
      (ck → s2.clock ≠ 0) →
      evaluate ck env' (if ck then {s2 with clock := s2.clock - 1} else s2) e (s3, Rval v') →
      update_thunk (REVERSE vs2 ++ [v] ++ vs1) s3.refs [v'] = none →
      evaluate_ctxt ck env s1 (Capp op vs1 () es) v (s3, Rerr (Rabort Rtype_error))
  /- HOL4: (∀ck e env env' es f op refs s1 s2 s3 v v' vs1 vs2. op = ThunkOp ForceThunk ∧ evaluate_list ck env s1 es (s2,Rval vs2) ∧ dest_thunk (REVERSE vs2 ++ [v] ++ vs1) s2.refs = IsThunk NotEvaluated f ∧ do_opapp [f; Conv NONE []] = SOME (env',e) ∧ (ck ⇒ s2.clock ≠ 0) ∧ evaluate ck env' (if ck then s2 with clock := s2.clock − 1 else s2) e (s3,Rval v') ∧ update_thunk (REVERSE vs2 ++ [v] ++ vs1) s3.refs [v'] = SOME refs ⇒ evaluate_ctxt ck env s1 (Capp op vs1 () es) v (s3 with refs := refs,Rval v')) -/
  | forceValue {ck : Prop} {e} {env : sem_env semanticPrimitives.v} {env' : sem_env semanticPrimitives.v} {es} {f} {op} {refs} {s1 : state φ} {s2 : state φ} {s3 : state φ} {v} {v'} {vs1} {vs2} :
      op = ThunkOp ForceThunk →
      evaluate_list ck env s1 es (s2, Rval vs2) →
      dest_thunk (REVERSE vs2 ++ [v] ++ vs1) s2.refs = IsThunk NotEvaluated f →
      do_opapp [f, Conv none []] = some (env', e) →
      (ck → s2.clock ≠ 0) →
      evaluate ck env' (if ck then {s2 with clock := s2.clock - 1} else s2) e (s3, Rval v') →
      update_thunk (REVERSE vs2 ++ [v] ++ vs1) s3.refs [v'] = some refs →
      evaluate_ctxt ck env s1 (Capp op vs1 () es) v ({s3 with refs := refs}, Rval v')
  /- HOL4: (∀a b ck env loc s1 v. dest_thunk [v] s1.refs = BadRef ∨ dest_thunk [v] s1.refs = IsThunk a b ∨ dest_thunk [v] s1.refs = NotThunk ∧ store_assign loc (Thunk Evaluated v) s1.refs = NONE ⇒ evaluate_ctxt ck env s1 (Cforce loc) v (s1,Rerr (Rabort Rtype_error))) -/
  | forceStoreBad {a} {b} {ck : Prop} {env : sem_env semanticPrimitives.v} {loc} {s1 : state φ} {v} :
      (dest_thunk [v] s1.refs = BadRef ∨ dest_thunk [v] s1.refs = IsThunk a b ∨
       (dest_thunk [v] s1.refs = NotThunk ∧ store_assign loc (Thunk Evaluated v) s1.refs = none)) →
      evaluate_ctxt ck env s1 (Cforce loc) v (s1, Rerr (Rabort Rtype_error))
  /- HOL4: (∀ck env loc refs s1 v. dest_thunk [v] s1.refs = NotThunk ∧ store_assign loc (Thunk Evaluated v) s1.refs = SOME refs ⇒ evaluate_ctxt ck env s1 (Cforce loc) v (s1 with refs := refs,Rval v)) -/
  | forceStoreValue {ck : Prop} {env : sem_env semanticPrimitives.v} {loc} {refs} {s1 : state φ} {v} :
      dest_thunk [v] s1.refs = NotThunk →
      store_assign loc (Thunk Evaluated v) s1.refs = some refs →
      evaluate_ctxt ck env s1 (Cforce loc) v ({s1 with refs := refs}, Rval v)
  /- HOL4: (∀beq ck env es op s1 s2 v v1 v2 vs1 vs2. op = PtrEq ∧ evaluate_list ck env s1 es (s2,Rval vs2) ∧ REVERSE vs2 ++ [v] ++ vs1 = [v1; v2] ∧ do_eq v1 v2 = Eq_val beq ⇒ evaluate_ctxt ck env s1 (Capp op vs1 () es) v (s2 with ptr_eq_oracle := s2.ptr_eq_oracle⦇0 ↦ shift_seq 1 (s2.ptr_eq_oracle 0)⦈, Rval (Boolv (beq ∧ s2.ptr_eq_oracle 0 0)))) -/
  | ptrEq {beq} {ck : Prop} {env : sem_env semanticPrimitives.v} {es} {op} {s1 : state φ} {s2 : state φ} {v} {v1} {v2} {vs1} {vs2} :
      op = PtrEq →
      evaluate_list ck env s1 es (s2, Rval vs2) →
      REVERSE vs2 ++ [v] ++ vs1 = [v1, v2] →
      do_eq v1 v2 = Eq_val beq →
      evaluate_ctxt ck env s1 (Capp op vs1 () es) v ({s2 with ptr_eq_oracle := UPDATE 0 (shift_seq 1 (s2.ptr_eq_oracle 0)) s2.ptr_eq_oracle}, Rval (Boolv (beq ∧ s2.ptr_eq_oracle 0 0)))
  /- HOL4: (∀ck env es op s1 s2 v v1 v2 vs1 vs2. op = PtrEq ∧ evaluate_list ck env s1 es (s2,Rval vs2) ∧ REVERSE vs2 ++ [v] ++ vs1 = [v1; v2] ∧ do_eq v1 v2 = Eq_type_error ⇒ evaluate_ctxt ck env s1 (Capp op vs1 () es) v (s2,Rerr (Rabort Rtype_error))) -/
  | ptrEqBad {ck : Prop} {env : sem_env semanticPrimitives.v} {es} {op} {s1 : state φ} {s2 : state φ} {v} {v1} {v2} {vs1} {vs2} :
      op = PtrEq →
      evaluate_list ck env s1 es (s2, Rval vs2) →
      REVERSE vs2 ++ [v] ++ vs1 = [v1, v2] →
      do_eq v1 v2 = Eq_type_error →
      evaluate_ctxt ck env s1 (Capp op vs1 () es) v (s2, Rerr (Rabort Rtype_error))
  /- HOL4: (∀ck env es op s1 s2 v vs1 vs2. op = PtrEq ∧ evaluate_list ck env s1 es (s2,Rval vs2) ∧ LENGTH (REVERSE vs2 ++ [v] ++ vs1) ≠ 2 ⇒ evaluate_ctxt ck env s1 (Capp op vs1 () es) v (s2,Rerr (Rabort Rtype_error))) -/
  | ptrEqArity {ck : Prop} {env : sem_env semanticPrimitives.v} {es} {op} {s1 : state φ} {s2 : state φ} {v} {vs1} {vs2} :
      op = PtrEq →
      evaluate_list ck env s1 es (s2, Rval vs2) →
      LENGTH (REVERSE vs2 ++ [v] ++ vs1) ≠ 2 →
      evaluate_ctxt ck env s1 (Capp op vs1 () es) v (s2, Rerr (Rabort Rtype_error))
  /- HOL4: (∀ck env es op s1 s2 v vs1 vs2. (op ≠ Opapp ∧ op ≠ ThunkOp ForceThunk ∧ op ≠ PtrEq) ∧ evaluate_list ck env s1 es (s2,Rval vs2) ∧ do_app (s2.refs,s2.ffi) op (REVERSE vs2 ++ [v] ++ vs1) = NONE ⇒ evaluate_ctxt ck env s1 (Capp op vs1 () es) v (s2,Rerr (Rabort Rtype_error))) -/
  | appFailure {ck : Prop} {env : sem_env semanticPrimitives.v} {es} {op} {s1 : state φ} {s2 : state φ} {v} {vs1} {vs2} :
      (op ≠ Opapp ∧ op ≠ ThunkOp ForceThunk ∧ op ≠ PtrEq) →
      evaluate_list ck env s1 es (s2, Rval vs2) →
      do_app (s2.refs, s2.ffi) op (REVERSE vs2 ++ [v] ++ vs1) = none →
      evaluate_ctxt ck env s1 (Capp op vs1 () es) v (s2, Rerr (Rabort Rtype_error))
  /- HOL4: (∀ck env err es op s s' v vs. evaluate_list ck env s es (s',Rerr err) ⇒ evaluate_ctxt ck env s (Capp op vs () es) v (s',Rerr err)) -/
  | appArgErr {ck : Prop} {env : sem_env semanticPrimitives.v} {err} {es} {op} {s : state φ} {s' : state φ} {v} {vs} :
      evaluate_list ck env s es (s', Rerr err) →
      evaluate_ctxt ck env s (Capp op vs () es) v (s', Rerr err)
  /- HOL4: (∀bv ck e' e2 env lop s v. do_log lop v e2 = SOME (Exp e') ∧ evaluate ck env s e' bv ⇒ evaluate_ctxt ck env s (Clog lop () e2) v bv) -/
  | logExp {bv} {ck : Prop} {e'} {e2} {env : sem_env semanticPrimitives.v} {lop} {s : state φ} {v} :
      do_log lop v e2 = some (semanticPrimitives.Exp e') →
      evaluate ck env s e' bv →
      evaluate_ctxt ck env s (Clog lop () e2) v bv
  /- HOL4: (∀ck e2 env lop s v v'. do_log lop v e2 = SOME (Val v') ⇒ evaluate_ctxt ck env s (Clog lop () e2) v (s,Rval v')) -/
  | logVal {ck : Prop} {e2} {env : sem_env semanticPrimitives.v} {lop} {s : state φ} {v} {v'} :
      do_log lop v e2 = some (semanticPrimitives.Val v') →
      evaluate_ctxt ck env s (Clog lop () e2) v (s, Rval v')
  /- HOL4: (∀ck e2 env lop s v. do_log lop v e2 = NONE ⇒ evaluate_ctxt ck env s (Clog lop () e2) v (s,Rerr (Rabort Rtype_error))) -/
  | logBad {ck : Prop} {e2} {env : sem_env semanticPrimitives.v} {lop} {s : state φ} {v} :
      do_log lop v e2 = none →
      evaluate_ctxt ck env s (Clog lop () e2) v (s, Rerr (Rabort Rtype_error))
  /- HOL4: (∀bv ck e' e2 e3 env s v. do_if v e2 e3 = SOME e' ∧ evaluate ck env s e' bv ⇒ evaluate_ctxt ck env s (Cif () e2 e3) v bv) -/
  | ifVal {bv} {ck : Prop} {e'} {e2} {e3} {env : sem_env semanticPrimitives.v} {s : state φ} {v} :
      do_if v e2 e3 = some e' →
      evaluate ck env s e' bv →
      evaluate_ctxt ck env s (Cif () e2 e3) v bv
  /- HOL4: (∀ck e2 e3 env s v. do_if v e2 e3 = NONE ⇒ evaluate_ctxt ck env s (Cif () e2 e3) v (s,Rerr (Rabort Rtype_error))) -/
  | ifBad {ck : Prop} {e2} {e3} {env : sem_env semanticPrimitives.v} {s : state φ} {v} :
      do_if v e2 e3 = none →
      evaluate_ctxt ck env s (Cif () e2 e3) v (s, Rerr (Rabort Rtype_error))
  /- HOL4: (∀bv ck env err_v pes s v. evaluate_match ck env s v pes err_v bv ⇒ evaluate_ctxt ck env s (Cmat () pes err_v) v bv) -/
  | mat {bv} {ck : Prop} {env : sem_env semanticPrimitives.v} {err_v} {pes} {s : state φ} {v} :
      evaluate_match ck env s v pes err_v bv →
      evaluate_ctxt ck env s (Cmat () pes err_v) v bv
  /- HOL4: (∀bv ck env err_v pes s v. evaluate_match ck env s v pes err_v bv ∧ can_pmatch_all env.c s.refs (MAP FST pes) v ⇒ evaluate_ctxt ck env s (Cmat_check () pes err_v) v bv) -/
  | matChecked {bv} {ck : Prop} {env : sem_env semanticPrimitives.v} {err_v} {pes} {s : state φ} {v} :
      evaluate_match ck env s v pes err_v bv →
      can_pmatch_all env.c s.refs (MAP Prod.fst pes) v →
      evaluate_ctxt ck env s (Cmat_check () pes err_v) v bv
  /- HOL4: (∀ck env err_v pes s v. ¬can_pmatch_all env.c s.refs (MAP FST pes) v ⇒ evaluate_ctxt ck env s (Cmat_check () pes err_v) v (s,Rerr (Rabort Rtype_error))) -/
  | matBad {ck : Prop} {env : sem_env semanticPrimitives.v} {err_v} {pes} {s : state φ} {v} :
      ¬ can_pmatch_all env.c s.refs (MAP Prod.fst pes) v →
      evaluate_ctxt ck env s (Cmat_check () pes err_v) v (s, Rerr (Rabort Rtype_error))
  /- HOL4: (∀bv ck e2 env n s v. evaluate ck (env with v := nsOptBind n v env.v) s e2 bv ⇒ evaluate_ctxt ck env s (Clet n () e2) v bv) -/
  | letValue {bv} {ck : Prop} {e2} {env : sem_env semanticPrimitives.v} {n} {s : state φ} {v} :
      evaluate ck {env with v := nsOptBind n v env.v} s e2 bv →
      evaluate_ctxt ck env s (Clet n () e2) v bv
  /- HOL4: (∀ck cn env es s1 s2 v v' vs vs'. do_con_check env.c cn (LENGTH vs + LENGTH es + 1) ∧ build_conv env.c cn (REVERSE vs' ++ [v] ++ vs) = SOME v' ∧ evaluate_list ck env s1 es (s2,Rval vs') ⇒ evaluate_ctxt ck env s1 (Ccon cn vs () es) v (s2,Rval v')) -/
  | conVal {ck : Prop} {cn} {env : sem_env semanticPrimitives.v} {es} {s1 : state φ} {s2 : state φ} {v} {v'} {vs} {vs'} :
      do_con_check env.c cn (LENGTH vs + LENGTH es + 1) →
      build_conv env.c cn (REVERSE vs' ++ [v] ++ vs) = some v' →
      evaluate_list ck env s1 es (s2, Rval vs') →
      evaluate_ctxt ck env s1 (Ccon cn vs () es) v (s2, Rval v')
  /- HOL4: (∀ck cn env es s v vs. ¬do_con_check env.c cn (LENGTH vs + LENGTH es + 1) ⇒ evaluate_ctxt ck env s (Ccon cn vs () es) v (s,Rerr (Rabort Rtype_error))) -/
  | conBad {ck : Prop} {cn} {env : sem_env semanticPrimitives.v} {es} {s : state φ} {v} {vs} :
      ¬ do_con_check env.c cn (LENGTH vs + LENGTH es + 1) →
      evaluate_ctxt ck env s (Ccon cn vs () es) v (s, Rerr (Rabort Rtype_error))
  /- HOL4: (∀ck cn env err es s s' v vs. do_con_check env.c cn (LENGTH vs + LENGTH es + 1) ∧ evaluate_list ck env s es (s',Rerr err) ⇒ evaluate_ctxt ck env s (Ccon cn vs () es) v (s',Rerr err)) -/
  | conErr {ck : Prop} {cn} {env : sem_env semanticPrimitives.v} {err} {es} {s : state φ} {s' : state φ} {v} {vs} :
      do_con_check env.c cn (LENGTH vs + LENGTH es + 1) →
      evaluate_list ck env s es (s', Rerr err) →
      evaluate_ctxt ck env s (Ccon cn vs () es) v (s', Rerr err)
  /- HOL4: (∀ck env s t v. evaluate_ctxt ck env s (Ctannot () t) v (s,Rval v)) -/
  | tannot {ck : Prop} {env : sem_env semanticPrimitives.v} {s : state φ} {t} {v} :
      evaluate_ctxt ck env s (Ctannot () t) v (s, Rval v)
  /- HOL4: (∀ck env l s v. evaluate_ctxt ck env s (Clannot () l) v (s,Rval v)) -/
  | lannot {ck : Prop} {env : sem_env semanticPrimitives.v} {l} {s : state φ} {v} :
      evaluate_ctxt ck env s (Clannot () l) v (s, Rval v)
  /- HOL4: (∀ck env s sa v. check_shape env.c sa v ⇒ evaluate_ctxt ck env s (Cassert () sa) v (s,Rval v)) -/
  | assertVal {ck : Prop} {env : sem_env semanticPrimitives.v} {s : state φ} {sa} {v} :
      check_shape env.c sa v →
      evaluate_ctxt ck env s (Cassert () sa) v (s, Rval v)
  /- HOL4: ∀ck env s sa v. ¬check_shape env.c sa v ⇒ evaluate_ctxt ck env s (Cassert () sa) v (s,Rerr (Rabort Rtype_error)) -/
  | assertBad {ck : Prop} {env : sem_env semanticPrimitives.v} {s : state φ} {sa} {v} :
      ¬ check_shape env.c sa v →
      evaluate_ctxt ck env s (Cassert () sa) v (s, Rerr (Rabort Rtype_error))

/- HOL4: Inductive evaluate_ctxts: -/
inductive evaluate_ctxts {φ : Type} (ck : Prop) : state φ → List ctxt → result v v → state φ × result v v → Prop where
  /- HOL4: (∀res s. evaluate_ctxts ck s [] res (s,res)) -/
  | nil {res} {s : state φ} :
      evaluate_ctxts ck s [] res (s, res)
  /- HOL4: (∀bv c cs env res s1 s2 v. evaluate_ctxt ck env s1 c v (s2,res) ∧ evaluate_ctxts ck s2 cs res bv ⇒ evaluate_ctxts ck s1 ((c,env)::cs) (Rval v) bv) -/
  | value {bv} {c} {cs} {env : sem_env semanticPrimitives.v} {res} {s1 : state φ} {s2 : state φ} {v} :
      evaluate_ctxt ck env s1 c v (s2, res) →
      evaluate_ctxts ck s2 cs res bv →
      evaluate_ctxts ck s1 ((c, env)::cs) (Rval v) bv
  /- HOL4: (∀bv c cs env err s. evaluate_ctxts ck s cs (Rerr err) bv ∧ ((∀pes. c ≠ Chandle () pes) ∨ ∀v. err ≠ Rraise v) ⇒ evaluate_ctxts ck s ((c,env)::cs) (Rerr err) bv) -/
  | propagate {bv} {c} {cs} {env : sem_env semanticPrimitives.v} {err} {s : state φ} :
      evaluate_ctxts ck s cs (Rerr err) bv →
      ((∀ pes, c ≠ Chandle () pes) ∨ ∀ v, err ≠ Rraise v) →
      evaluate_ctxts ck s ((c, env)::cs) (Rerr err) bv
  /- HOL4: (∀cs env pes res2 s v. ¬can_pmatch_all env.c s.refs (MAP FST pes) v ∧ evaluate_ctxts ck s cs (Rerr (Rabort Rtype_error)) res2 ⇒ evaluate_ctxts ck s ((Chandle () pes,env)::cs) (Rerr (Rraise v)) res2) -/
  | handlerBad {cs} {env : sem_env semanticPrimitives.v} {pes} {res2} {s : state φ} {v} :
      ¬ can_pmatch_all env.c s.refs (MAP Prod.fst pes) v →
      evaluate_ctxts ck s cs (Rerr (Rabort Rtype_error)) res2 →
      evaluate_ctxts ck s ((Chandle () pes, env)::cs) (Rerr (Rraise v)) res2
  /- HOL4: ∀cs env pes res1 res2 s s' v. evaluate_match ck env s v pes v (s',res1) ∧ can_pmatch_all env.c s.refs (MAP FST pes) v ∧ evaluate_ctxts ck s' cs res1 res2 ⇒ evaluate_ctxts ck s ((Chandle () pes,env)::cs) (Rerr (Rraise v)) res2 -/
  | handler {cs} {env : sem_env semanticPrimitives.v} {pes} {res1} {res2} {s : state φ} {s' : state φ} {v} :
      evaluate_match ck env s v pes v (s', res1) →
      can_pmatch_all env.c s.refs (MAP Prod.fst pes) v →
      evaluate_ctxts ck s' cs res1 res2 →
      evaluate_ctxts ck s ((Chandle () pes, env)::cs) (Rerr (Rraise v)) res2

/- HOL4: Inductive evaluate_state: -/
inductive evaluate_state {φ : Type} (ck : Prop) : (sem_env v × state φ × exp_val_exn × List ctxt) → state φ × result v v → Prop where
  /- HOL4: (∀bv c clk e env res s st. evaluate ck env (s with clock := clk) e (st,res) ∧ evaluate_ctxts ck st c res bv ⇒ evaluate_state ck (env,s,Exp e,c) bv) -/
  | expression {bv} {c} {clk} {e} {env : sem_env semanticPrimitives.v} {res} {s : state φ} {st : state φ} :
      evaluate ck env {s with clock := clk} e (st, res) →
      evaluate_ctxts ck st c res bv →
      evaluate_state ck (env, s, smallStep.Exp e, c) bv
  /- HOL4: (∀bv c clk env s v. evaluate_ctxts ck (s with clock := clk) c (Rval v) bv ⇒ evaluate_state ck (env,s,Val v,c) bv) -/
  | value {bv} {c} {clk} {env : sem_env semanticPrimitives.v} {s : state φ} {v} :
      evaluate_ctxts ck {s with clock := clk} c (Rval v) bv →
      evaluate_state ck (env, s, smallStep.Val v, c) bv
  /- HOL4: ∀bv c clk env s v. evaluate_ctxts ck (s with clock := clk) c (Rerr (Rraise v)) bv ⇒ evaluate_state ck (env,s,Exn v,c) bv -/
  | exception {bv} {c} {clk} {env : sem_env semanticPrimitives.v} {s : state φ} {v} :
      evaluate_ctxts ck {s with clock := clk} c (Rerr (Rraise v)) bv →
      evaluate_state ck (env, s, Exn v, c) bv

/- HOL4: lift_dec_result mn (Rval env) = Rval (lift_dec_env mn env) ∧
         lift_dec_result mn (Rerr r) = Rerr r -/
def lift_dec_result (mn : modN) : result (sem_env α) β → result (sem_env α) β
  | .Rval env => .Rval (lift_dec_env mn env)
  | .Rerr err => .Rerr err

/- HOL4: Inductive evaluate_dec_ctxt: -/
inductive evaluate_dec_ctxt {φ : Type} (ck : Prop) (benv : sem_env v) (s : state φ) : decl_ctxt_frame → sem_env v → state φ × result (sem_env v) v → Prop where
  /- HOL4: (∀ds env env' mn r s'. evaluate_decs ck (env' +++ env +++ benv) s ds (s',r) ⇒ evaluate_dec_ctxt ck benv s (Cdmod mn env ds) env' (s',lift_dec_result mn (combine_dec_result (env' +++ env) r))) -/
  | moduleFrame {ds} {env : sem_env semanticPrimitives.v} {env' : sem_env semanticPrimitives.v} {mn} {r} {s' : state φ} :
      evaluate_decs ck (env' +++ env +++ benv) s ds (s', r) →
      evaluate_dec_ctxt ck benv s (Cdmod mn env ds) env' (s', lift_dec_result mn (combine_dec_result (env' +++ env) r))
  /- HOL4: (∀env' err gds lds lenv ls. evaluate_decs ck (env' +++ lenv +++ benv) s lds (ls,Rerr err) ⇒ evaluate_dec_ctxt ck benv s (CdlocalL lenv lds gds) env' (ls,Rerr err)) -/
  | localError {env' : sem_env semanticPrimitives.v} {err} {gds} {lds} {lenv : sem_env semanticPrimitives.v} {ls : state φ} :
      evaluate_decs ck (env' +++ lenv +++ benv) s lds (ls, Rerr err) →
      evaluate_dec_ctxt ck benv s (CdlocalL lenv lds gds) env' (ls, Rerr err)
  /- HOL4: (∀env' gds gs lds lenv lenv' ls r. evaluate_decs ck (env' +++ lenv +++ benv) s lds (ls,Rval lenv') ∧ evaluate_decs ck (lenv' +++ env' +++ lenv +++ benv) ls gds (gs,r) ⇒ evaluate_dec_ctxt ck benv s (CdlocalL lenv lds gds) env' (gs,r)) -/
  | localLeft {env' : sem_env semanticPrimitives.v} {gds} {gs : state φ} {lds} {lenv : sem_env semanticPrimitives.v} {lenv' : sem_env semanticPrimitives.v} {ls : state φ} {r} :
      evaluate_decs ck (env' +++ lenv +++ benv) s lds (ls, Rval lenv') →
      evaluate_decs ck (lenv' +++ env' +++ lenv +++ benv) ls gds (gs, r) →
      evaluate_dec_ctxt ck benv s (CdlocalL lenv lds gds) env' (gs, r)
  /- HOL4: ∀env' gds genv gs lenv r. evaluate_decs ck (env' +++ genv +++ lenv +++ benv) s gds (gs,r) ⇒ evaluate_dec_ctxt ck benv s (CdlocalG lenv genv gds) env' (gs,combine_dec_result (env' +++ genv) r) -/
  | localRight {env' : sem_env semanticPrimitives.v} {gds} {genv : sem_env semanticPrimitives.v} {gs : state φ} {lenv : sem_env semanticPrimitives.v} {r} :
      evaluate_decs ck (env' +++ genv +++ lenv +++ benv) s gds (gs, r) →
      evaluate_dec_ctxt ck benv s (CdlocalG lenv genv gds) env' (gs, combine_dec_result (env' +++ genv) r)

/- HOL4: Inductive evaluate_dec_ctxts: -/
inductive evaluate_dec_ctxts {φ : Type} (ck : Prop) (benv : sem_env v) : state φ → decl_ctxt → result (sem_env v) v → state φ × result (sem_env v) v → Prop where
  /- HOL4: (∀r s. evaluate_dec_ctxts ck benv s [] r (s,r)) -/
  | nil {r} {s : state φ} :
      evaluate_dec_ctxts ck benv s [] r (s, r)
  /- HOL4: (∀c cs env r res s1 s2. evaluate_dec_ctxt ck (collapse_env benv cs) s1 c env (s2,r) ∧ evaluate_dec_ctxts ck benv s2 cs r res ⇒ evaluate_dec_ctxts ck benv s1 (c::cs) (Rval env) res) -/
  | cons {c} {cs} {env : sem_env semanticPrimitives.v} {r} {res} {s1 : state φ} {s2 : state φ} :
      evaluate_dec_ctxt ck (collapse_env benv cs) s1 c env (s2, r) →
      evaluate_dec_ctxts ck benv s2 cs r res →
      evaluate_dec_ctxts ck benv s1 (c::cs) (Rval env) res
  /- HOL4: ∀cs err s. evaluate_dec_ctxts ck benv s cs (Rerr err) (s,Rerr err) -/
  | error {cs} {err} {s : state φ} :
      evaluate_dec_ctxts ck benv s cs (Rerr err) (s, Rerr err)

/- HOL4: Inductive evaluate_dec_state: -/
inductive evaluate_dec_state {φ : Type} (ck : Prop) (benv : sem_env v) : small_decl_state φ → state φ × result (sem_env v) v → Prop where
  /- HOL4: (∀clk dcs env res st. evaluate_dec_ctxts ck benv (st with clock := clk) dcs (Rval env) res ⇒ evaluate_dec_state ck benv (st,Env env,dcs) res) -/
  | env {clk} {dcs} {env : sem_env semanticPrimitives.v} {res} {st : state φ} :
      evaluate_dec_ctxts ck benv {st with clock := clk} dcs (Rval env) res →
      evaluate_dec_state ck benv (st, smallStep.Env env, dcs) res
  /- HOL4: (∀clk d dcs r res st st'. evaluate_dec ck (collapse_env benv dcs) (st with clock := clk) d (st',r) ∧ evaluate_dec_ctxts ck benv st' dcs r res ⇒ evaluate_dec_state ck benv (st,Decl d,dcs) res) -/
  | decl {clk} {d} {dcs} {r} {res} {st : state φ} {st' : state φ} :
      evaluate_dec ck (collapse_env benv dcs) {st with clock := clk} d (st', r) →
      evaluate_dec_ctxts ck benv st' dcs r res →
      evaluate_dec_state ck benv (st, Decl d, dcs) res
  /- HOL4: (∀cs dcs env err ev locs pat st st'. evaluate_state ck (env,st,ev,cs) (st',Rerr err) ⇒ evaluate_dec_state ck benv (st,ExpVal env ev cs locs pat,dcs) (st',Rerr err)) -/
  | expError {cs} {dcs} {env : sem_env semanticPrimitives.v} {err} {ev} {locs} {pat} {st : state φ} {st' : state φ} :
      evaluate_state ck (env, st, ev, cs) (st', Rerr err) →
      evaluate_dec_state ck benv (st, ExpVal env ev cs locs pat, dcs) (st', Rerr err)
  /- HOL4: (∀cs dcs env ev locs pats st st' v. evaluate_state ck (env,st,ev,cs) (st',Rval v) ∧ (ALL_DISTINCT (pat_bindings pats) ⇒ pmatch (collapse_env benv dcs).c st'.refs pats v [] = Match_type_error) ⇒ evaluate_dec_state ck benv (st,ExpVal env ev cs locs pats,dcs) (st',Rerr (Rabort Rtype_error))) -/
  | matchBad {cs} {dcs} {env : sem_env semanticPrimitives.v} {ev} {locs} {pats} {st : state φ} {st' : state φ} {v} :
      evaluate_state ck (env, st, ev, cs) (st', Rval v) →
      (ALL_DISTINCT (pat_bindings pats) → pmatch (collapse_env benv dcs).c st'.refs pats v [] = Match_type_error) →
      evaluate_dec_state ck benv (st, ExpVal env ev cs locs pats, dcs) (st', Rerr (Rabort Rtype_error))
  /- HOL4: (∀cs dcs env ev locs pats st st' v. evaluate_state ck (env,st,ev,cs) (st',Rval v) ∧ ALL_DISTINCT (pat_bindings pats) ∧ pmatch (collapse_env benv dcs).c st'.refs pats v [] = No_match ⇒ evaluate_dec_state ck benv (st,ExpVal env ev cs locs pats,dcs) (st',Rerr (Rraise bind_exn_v))) -/
  | matchFail {cs} {dcs} {env : sem_env semanticPrimitives.v} {ev} {locs} {pats} {st : state φ} {st' : state φ} {v} :
      evaluate_state ck (env, st, ev, cs) (st', Rval v) →
      ALL_DISTINCT (pat_bindings pats) →
      pmatch (collapse_env benv dcs).c st'.refs pats v [] = No_match →
      evaluate_dec_state ck benv (st, ExpVal env ev cs locs pats, dcs) (st', Rerr (Rraise bind_exn_v))
  /- HOL4: ∀cs dcs env ev locs new_vals pats res st st' v. evaluate_state ck (env,st,ev,cs) (st',Rval v) ∧ ALL_DISTINCT (pat_bindings pats) ∧ pmatch (collapse_env benv dcs).c st'.refs pats v [] = Match new_vals ∧ evaluate_dec_ctxts ck benv st' dcs (Rval <|v := alist_to_ns new_vals; c := nsEmpty|>) res ⇒ evaluate_dec_state ck benv (st,ExpVal env ev cs locs pats,dcs) res -/
  | matchVal {cs} {dcs} {env : sem_env semanticPrimitives.v} {ev} {locs} {new_vals} {pats} {res} {st : state φ} {st' : state φ} {v} :
      evaluate_state ck (env, st, ev, cs) (st', Rval v) →
      ALL_DISTINCT (pat_bindings pats) →
      pmatch (collapse_env benv dcs).c st'.refs pats v [] = Match new_vals →
      evaluate_dec_ctxts ck benv st' dcs (Rval ⟨alist_to_ns new_vals, nsEmpty⟩) res →
      evaluate_dec_state ck benv (st, ExpVal env ev cs locs pats, dcs) res

end bigSmallInvariants
