/-
  Translation of CakeML `semantics/evaluateScript.sml` (milestone 1).
  Everything of HOL4 theory `evaluate` is in namespace `evaluate`.
  Ancestors: fpSem ast namespace ffi semanticPrimitives.
  `evaluate`, `evaluate_match` and `evaluate_decs` are one mutual definition, as in HOL4,
  written with `fix_clock` (the source form). Termination: lexicographic on
  (clock, size of the list argument), using that `fix_clock s x` never has a larger clock
  than `s` (lemmas in namespace `Aux`).
-/
import CakeML.Semantics.SemanticPrimitives
open Classical
set_option linter.unusedVariables false

noncomputable section

namespace evaluate
open HOL misc ast «namespace» ffi fpSem mlstring semanticPrimitives

/- HOL4: Definition fix_clock_def:
  fix_clock s (s',res) =
    (s' with clock := if s'.clock ≤ s.clock then s'.clock else s.clock, res) -/
def fix_clock {α β γ : Type} (s : state α) : state β × γ → state β × γ
  | (s', res) => ({ s' with clock := if s'.clock ≤ s.clock then s'.clock else s.clock }, res)

/- HOL4: Definition dec_clock_def:
  dec_clock s = (s with clock := s.clock − 1) -/
def dec_clock {α : Type} (s : state α) : state α := { s with clock := s.clock - 1 }

/- HOL4: Definition skip_ptr_eq_def:
  skip_ptr_eq (k:num) (po:num -> num -> bool) = (0 =+ shift_seq k (po 0)) po -/
def skip_ptr_eq (k : Nat) (po : Nat → Nat → Prop) : Nat → Nat → Prop :=
  UPDATE 0 (shift_seq k (po 0)) po

/- HOL4: Definition do_eval_res_def:
  do_eval_res vs (s:'ffi state) :
    'ffi state # (v + v sem_env # dec list, v) result =
    case do_eval vs s.eval_state of
    | NONE => (s,Rerr (Rabort Rtype_error))
    | SOME (env1,decs,es1) =>
      case (s.eval_state,vs) of
      | (SOME es,[Env env id; decs_v]) =>
        if FST (s.eval_oracle (es.initialised,es.history,(id,decs_v))) then
          (s with <| eval_state := es1
                   ; ptr_eq_oracle := shift_seq 1 s.ptr_eq_oracle |>,
           Rval (INR (env1,decs)))
        else
          (s with ptr_eq_oracle :=
             skip_ptr_eq
               (SND (s.eval_oracle (es.initialised,es.history,(id,decs_v)))
                  es.closure s.refs s.ptr_eq_oracle)
               s.ptr_eq_oracle,
           Rval (INL (Conv NONE [Env env id;
                                 Litv (StrLit «Compiler error»)])))
      | _ => (s,Rerr (Rabort Rtype_error)) -/
def do_eval_res {φ : Type} (vs : List v) (s : state φ) :
    state φ × result (Sum v (sem_env v × List dec)) v :=
  match do_eval vs s.eval_state with
  | none => (s, Rerr (Rabort Rtype_error))
  | some (env1, decs, es1) =>
    match s.eval_state, vs with
    | some es, [Env env i, decs_v] =>
      if (s.eval_oracle (es.initialised, es.history, (i, decs_v))).1 then
        ({ s with eval_state := es1, ptr_eq_oracle := shift_seq 1 s.ptr_eq_oracle },
         Rval (Sum.inr (env1, decs)))
      else
        ({ s with ptr_eq_oracle := skip_ptr_eq ((s.eval_oracle (es.initialised, es.history, (i, decs_v))).2
                es.closure s.refs s.ptr_eq_oracle) s.ptr_eq_oracle },
         Rval (Sum.inl (Conv none [Env env i, Litv (StrLit (mlit "Compiler error"))])))
    | _, _ => (s, Rerr (Rabort Rtype_error))

/- HOL4: Definition list_result_def[simp]:
  list_result (Rval v) = Rval [v] ∧
  list_result (Rerr e) = Rerr e -/
def list_result {α β : Type} : result α β → result (List α) β
  | Rval x => Rval [x]
  | Rerr e => Rerr e

/- HOL4: Theorem fix_clock_IMP[local]:
  fix_clock s x = (s1,res) ==> s1.clock <= s.clock -/
theorem fix_clock_IMP {α β γ : Type} (s : state α) (x : state β × γ) (s1 : state β) (res : γ) :
    fix_clock s x = (s1, res) → s1.clock ≤ s.clock := by
  intro h
  obtain ⟨s0, r0⟩ := x
  simp only [fix_clock, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  dsimp only
  split <;> omega

/- HOL4: Definition sing_env_def:
  sing_env n v =
    <| v := nsBind n v nsEmpty; c := nsEmpty |> : v sem_env -/
def sing_env (n : varN) (x : v) : sem_env v := { v := nsBind n x nsEmpty, c := nsEmpty }

end evaluate

namespace Aux
open HOL ast semanticPrimitives evaluate

theorem fix_clock_le {α β γ : Type} {s : state α} {x : state β × γ} {s' : state β} {r : γ}
    (h : fix_clock s x = (s', r)) : s'.clock ≤ s.clock := by
  obtain ⟨s0, r0⟩ := x
  simp only [fix_clock, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  dsimp only
  split <;> omega

theorem dec_clock_clock {α : Type} (s : state α) : (dec_clock s).clock = s.clock - 1 := rfl

theorem lex_le {a a' b b' : Nat} (h1 : a' ≤ a) (h2 : b' < b) :
    Prod.Lex (· < ·) (· < ·) (a', b') (a, b) := by
  rcases Nat.lt_or_eq_of_le h1 with h | h
  · exact Prod.Lex.left _ _ h
  · subst h; exact Prod.Lex.right _ h2

theorem sizeOf_append {α : Type} [SizeOf α] (l1 l2 : List α) :
    sizeOf (l1 ++ l2) + 1 = sizeOf l1 + sizeOf l2 := by
  induction l1 with
  | nil => simp; omega
  | cons a l ih => simp; omega

theorem sizeOf_reverse {α : Type} [SizeOf α] (l : List α) : sizeOf l.reverse = sizeOf l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have := sizeOf_append l.reverse [a]
    simp at this ⊢; omega

theorem list_sizeOf_pos {α : Type} [SizeOf α] (l : List α) : 0 < sizeOf l := by
  cases l <;> simp; omega

theorem do_log_exp {l : lop} {x : v} {e e' : exp} (h : do_log l x e = some (Exp e')) : e' = e := by
  unfold do_log at h
  split at h
  · simp at h; exact h.symm
  · split at h <;> simp at h

theorem do_if_exp {x : v} {e1 e2 e : exp} (h : do_if x e1 e2 = some e) : e = e1 ∨ e = e2 := by
  unfold do_if at h
  split at h
  · simp at h; exact Or.inl h.symm
  · split at h <;> simp at h; exact Or.inr h.symm

/- Termination tactic for `evaluate`/`evaluate_match`/`evaluate_decs`: the clock never grows
  (`fix_clock_le`), `dec_clock` lowers it, otherwise the list argument gets smaller. -/
set_option hygiene false in
macro "eval_decr" : tactic => `(tactic| (
  all_goals (
    (try have hc := Aux.fix_clock_le h)
    (try have hc1 := Aux.fix_clock_le h1)
    (try have hl' := Aux.do_log_exp hl)
    (try subst hl')
    (try have hi' := Aux.do_if_exp hi)
    (try rcases hi' with rfl | rfl)
    (try have hp := Aux.list_sizeOf_pos pes)
    (try have hp1 := Aux.list_sizeOf_pos es)
    (try have hp2 := Aux.list_sizeOf_pos ds)
    all_goals (
      (try simp only [Aux.dec_clock_clock, REVERSE, Aux.sizeOf_reverse] at *)
      first
      | (apply Prod.Lex.right; simp <;> omega)
      | (apply Prod.Lex.left; omega)
      | (apply Aux.lex_le <;> (first | omega | (simp <;> omega)))))))

end Aux

namespace evaluate
open HOL misc ast «namespace» ffi fpSem mlstring semanticPrimitives

/- HOL4: Definition evaluate_def[nocompute]:
  evaluate st env [] = ((st:'ffi state),Rval [])
  ∧
  evaluate st env (e1::e2::es) =
    (case fix_clock st (evaluate st env [e1]) of
       (st',Rval v1) =>
         (case evaluate st' env (e2::es) of
            (st'',Rval vs) => (st'',Rval (HD v1::vs))
          | (st'',Rerr v8) => (st'',Rerr v8))
     | (st',Rerr v10) => (st',Rerr v10))
  ∧
  evaluate st env [Lit l] = (st,Rval [Litv l])
  ∧
  evaluate st env [Raise e] =
    (case evaluate st env [e] of
       (st',Rval v) => (st',Rerr (Rraise (HD v)))
     | (st',Rerr v8) => (st',Rerr v8))
  ∧
  evaluate st env [Handle e pes] =
    (case fix_clock st (evaluate st env [e]) of
       (st',Rval v7) => (st',Rval v7)
     | (st',Rerr (Rraise v)) =>
       if can_pmatch_all env.c st'.refs (MAP FST pes) v then
         evaluate_match st' env v pes v
       else (st',Rerr (Rabort Rtype_error))
     | (st',Rerr (Rabort v12)) => (st',Rerr (Rabort v12)))
  ∧
  evaluate st env [Con cn es] =
    (if do_con_check env.c cn (LENGTH es) then
       case evaluate st env (REVERSE es) of
         (st',Rval vs) =>
           (case build_conv env.c cn (REVERSE vs) of
              NONE => (st',Rerr (Rabort Rtype_error))
            | SOME v => (st',Rval [v]))
       | (st',Rerr v8) => (st',Rerr v8)
     else (st,Rerr (Rabort Rtype_error)))
  ∧
  evaluate st env [Var n] =
    (case nsLookup env.v n of
       NONE => (st,Rerr (Rabort Rtype_error))
     | SOME v => (st,Rval [v]))
  ∧
  evaluate st env [Fun x e] = (st,Rval [Closure env x e])
  ∧
  evaluate st env [App op es] =
   (case fix_clock st (evaluate st env (REVERSE es)) of
    (st', Rval vs) =>
    if op = Opapp then
        (case do_opapp (REVERSE vs) of
          SOME (env',e) =>
            if st'.clock = 0 then
              (st', Rerr (Rabort Rtimeout_error))
            else
              evaluate (dec_clock st') env'  [e]
        | NONE => (st', Rerr (Rabort Rtype_error))
        )
    else if op = ThunkOp ForceThunk then
        (case dest_thunk (REVERSE vs) st'.refs of
         | BadRef => (st', Rerr (Rabort Rtype_error))
         | NotThunk => (st', Rerr (Rabort Rtype_error))
         | IsThunk Evaluated v => (st', Rval [v])
         | IsThunk NotEvaluated f =>
            (case do_opapp [f; Conv NONE []] of
             | SOME (env',e) =>
                 if st'.clock = 0 then (st', Rerr (Rabort Rtimeout_error)) else
                   (case evaluate (dec_clock st') env' [e] of
                    | (st2, Rval vs2) =>
                        (case update_thunk (REVERSE vs) st2.refs vs2 of
                         | NONE => (st2, Rerr (Rabort Rtype_error))
                         | SOME refs => (st2 with refs := refs, Rval vs2))
                    | (st2, Rerr e) => (st2, Rerr e))
             | NONE => (st', Rerr (Rabort Rtype_error))))
    else if op = Eval then
      (case do_eval_init (REVERSE vs) st'.eval_state of
       | SOME es => (st' with eval_state := SOME es, Rval [Conv NONE []])
       | NONE =>
        (case fix_clock st' (do_eval_res (REVERSE vs) st') of
          (st1, Rval (INL v)) => (st1, Rval [v])
        | (st1, Rval (INR (env1, decs))) =>
            if st1.clock = 0 then
              (st1, Rerr (Rabort Rtimeout_error))
            else
              (case fix_clock (dec_clock st1)
                      (evaluate_decs (dec_clock st1) env1 decs) of
                (st2, Rval env2) => (case declare_env st2.eval_state
                  (extend_dec_env env2 env1) of
                  SOME (x, es2) => (( st2 with<| eval_state :=
                    (reset_env_generation st'.eval_state es2) |>),
                    Rval [Conv NONE [x; Litv (StrLit «»)]])
                | NONE => (st2, Rerr (Rabort Rtype_error)))
              | (st2, Rerr (Rabort a)) => (st2, Rerr (Rabort a))
              | (st2, Rerr e) => (( st2 with<| eval_state :=
                  (reset_env_generation st'.eval_state st2.eval_state) |>), Rerr e))
        | (st1, Rerr e) => (st1, Rerr e)))
    else if op = PtrEq then
       (case REVERSE vs of
          [v1; v2] =>
            (case do_eq v1 v2 of
               Eq_type_error => (st', Rerr (Rabort Rtype_error))
             | Eq_val b =>
                 (st' with ptr_eq_oracle :=
                    (0 =+ shift_seq 1 (st'.ptr_eq_oracle 0)) st'.ptr_eq_oracle,
                  Rval [Boolv (b ∧ st'.ptr_eq_oracle 0 0)]))
        | _ => (st', Rerr (Rabort Rtype_error)))
    else
        (case do_app (st'.refs,st'.ffi) op (REVERSE vs) of
          NONE => (st', Rerr (Rabort Rtype_error))
        | SOME ((refs,ffi),r) =>
            (( st' with<| refs := refs; ffi := ffi |>), list_result r))
    | res => res)
  ∧
  evaluate st env [Log lop e1 e2] =
    (case fix_clock st (evaluate st env [e1]) of
       (st',Rval v1) =>
         (case do_log lop (HD v1) e2 of
            NONE => (st',Rerr (Rabort Rtype_error))
          | SOME (Exp e) => evaluate st' env [e]
          | SOME (Val v) => (st',Rval [v]))
     | (st',Rerr v9) => (st',Rerr v9))
  ∧
  evaluate st env [If e1 e2 e3] =
    (case fix_clock st (evaluate st env [e1]) of
       (st',Rval v) =>
         (case do_if (HD v) e2 e3 of
            NONE => (st',Rerr (Rabort Rtype_error))
          | SOME e => evaluate st' env [e])
     | (st',Rerr v8) => (st',Rerr v8))
  ∧
  evaluate st env [Mat e pes] =
    (case fix_clock st (evaluate st env [e]) of
       (st',Rval v) =>
         if can_pmatch_all env.c st'.refs (MAP FST pes) (HD v) then
           evaluate_match st' env (HD v) pes bind_exn_v
         else (st',Rerr (Rabort Rtype_error))
     | (st',Rerr v8) => (st',Rerr v8))
  ∧
  evaluate st env [Let xo e1 e2] =
    (case fix_clock st (evaluate st env [e1]) of
       (st',Rval v) =>
         evaluate st' (env with v := nsOptBind xo (HD v) env.v) [e2]
     | (st',Rerr v8) => (st',Rerr v8))
  ∧
  evaluate st env [Letrec funs e] =
    (if ALL_DISTINCT (MAP (λ(x,y,z). x) funs) then
       evaluate st (env with v := build_rec_env funs env env.v) [e]
     else (st,Rerr (Rabort Rtype_error)))
  ∧
  evaluate st env [Tannot e t] = evaluate st env [e]
  ∧
  evaluate st env [Lannot e l] = evaluate st env [e]
  ∧
  evaluate st env [Open path e] =
    (case open_dec_env path env of
       NONE => (st,Rerr (Rabort Rtype_error))
     | SOME opened => evaluate st (extend_dec_env opened env) [e])
  ∧
  evaluate st env [Assert e sa] =
    (case evaluate st env [e] of
       (st',Rval v) =>
         if check_shape env.c sa (HD v) then (st',Rval v)
         else (st',Rerr (Rabort Rtype_error))
     | (st',Rerr err) => (st',Rerr err))
  ∧
  evaluate_match st env v [] err_v = (st,Rerr (Rraise err_v))
  ∧
  evaluate_match st env v ((p,e)::pes) err_v =
    (if ALL_DISTINCT (pat_bindings p) then
       case pmatch env.c st.refs p v [] of
         No_match => evaluate_match st env v pes err_v
       | Match_type_error => (st,Rerr (Rabort Rtype_error))
       | Match env_v' =>
         evaluate st (env with v := nsAppend (alist_to_ns env_v') env.v) [e]
     else (st,Rerr (Rabort Rtype_error)))
  ∧
  evaluate_decs st env [] = (st,Rval <|v := nsEmpty; c := nsEmpty|>)
  ∧
  evaluate_decs st env (d1::d2::ds) =
    (case fix_clock st (evaluate_decs st env [d1]) of
       (st1,Rval env1) =>
         (case evaluate_decs st1 (extend_dec_env env1 env) (d2::ds) of
            (st2,r) => (st2,combine_dec_result env1 r))
     | (st1,Rerr v7) => (st1,Rerr v7))
  ∧
  evaluate_decs st env [Dlet locs p e] =
    (if ALL_DISTINCT (pat_bindings p) ∧
        check_exp_constructors env.c e
     then
       case evaluate st env [e] of
         (st',Rval v) =>
           (st',
            case pmatch env.c st'.refs p (HD v) [] of
              No_match => Rerr (Rraise bind_exn_v)
            | Match_type_error => Rerr (Rabort Rtype_error)
            | Match new_vals =>
              Rval <|v := alist_to_ns new_vals; c := nsEmpty|>)
       | (st',Rerr err) => (st',Rerr err)
     else (st,Rerr (Rabort Rtype_error)))
  ∧
  evaluate_decs st env [Dletrec locs funs] =
    (st,
     if ALL_DISTINCT (MAP (λ(x,y,z). x) funs) ∧
        EVERY (λ(f,n,e). check_exp_constructors env.c e) funs
     then
       Rval <|v := build_rec_env funs env nsEmpty; c := nsEmpty|>
     else Rerr (Rabort Rtype_error))
  ∧
  evaluate_decs st env [Dtype locs tds] =
    (if EVERY check_dup_ctors tds then
       (st with next_type_stamp := st.next_type_stamp + LENGTH tds,
        Rval <|v := nsEmpty; c := build_tdefs st.next_type_stamp tds|>)
     else (st,Rerr (Rabort Rtype_error)))
  ∧
  evaluate_decs st env [Dtabbrev locs tvs tn t] =
    (st,Rval <|v := nsEmpty; c := nsEmpty|>)
  ∧
  evaluate_decs st env [Denv n] =
    (case declare_env st.eval_state env of
       NONE => (st,Rerr (Rabort Rtype_error))
     | SOME (x,es') =>
       (st with eval_state := es',Rval <|v := nsSing n x; c := nsEmpty|>))
  ∧
  evaluate_decs st env [Dexn locs cn ts] =
    (st with next_exn_stamp := st.next_exn_stamp + 1,
     Rval
       <|v := nsEmpty;
         c := nsSing cn (LENGTH ts,ExnStamp st.next_exn_stamp)|>)
  ∧
  evaluate_decs st env [Dopen locs path] =
    (case open_dec_env path env of
       NONE => (st,Rerr (Rabort Rtype_error))
     | SOME opened => (st,Rval opened))
  ∧
  evaluate_decs st env [Dmod mn ds] =
    (case evaluate_decs st env ds of
       (st',r) =>
         (st',
          case r of
            Rval env' =>
              Rval <|v := nsLift mn env'.v; c := nsLift mn env'.c|>
          | Rerr err => Rerr err))
  ∧
  evaluate_decs st env [Dlocal lds ds] =
    case fix_clock st (evaluate_decs st env lds) of
      (st1,Rval env1) => evaluate_decs st1 (extend_dec_env env1 env) ds
    | (st1,Rerr v7) => (st1,Rerr v7)
  (one source comment inside evaluate_decs omitted)
  Lean: `(0 =+ f) g` is `UPDATE 0 f g`; `Var n` is the constructor `Ident n`. -/
mutual
def evaluate {φ : Type} (st : state φ) (env : sem_env v) :
    List exp → state φ × result (List v) v
  | [] => (st, Rval [])
  | e1 :: e2 :: es =>
    match h : fix_clock st (evaluate st env [e1]) with
    | (st', Rval v1) =>
      match evaluate st' env (e2 :: es) with
      | (st'', Rval vs) => (st'', Rval (HD v1 :: vs))
      | (st'', Rerr v8) => (st'', Rerr v8)
    | (st', Rerr v10) => (st', Rerr v10)
  | [Lit l] => (st, Rval [Litv l])
  | [Raise e] =>
    match evaluate st env [e] with
    | (st', Rval x) => (st', Rerr (Rraise (HD x)))
    | (st', Rerr v8) => (st', Rerr v8)
  | [Handle e pes] =>
    match h : fix_clock st (evaluate st env [e]) with
    | (st', Rval v7) => (st', Rval v7)
    | (st', Rerr (Rraise x)) =>
      if can_pmatch_all env.c st'.refs (MAP Prod.fst pes) x then
        evaluate_match st' env x pes x
      else (st', Rerr (Rabort Rtype_error))
    | (st', Rerr (Rabort v12)) => (st', Rerr (Rabort v12))
  | [Con cn es] =>
    if do_con_check env.c cn (LENGTH es) then
      match evaluate st env (REVERSE es) with
      | (st', Rval vs) =>
        match build_conv env.c cn (REVERSE vs) with
        | none => (st', Rerr (Rabort Rtype_error))
        | some x => (st', Rval [x])
      | (st', Rerr v8) => (st', Rerr v8)
    else (st, Rerr (Rabort Rtype_error))
  | [Ident n] =>
    match nsLookup env.v n with
    | none => (st, Rerr (Rabort Rtype_error))
    | some x => (st, Rval [x])
  | [Fun x e] => (st, Rval [Closure env x e])
  | [App o es] =>
    match h : fix_clock st (evaluate st env (REVERSE es)) with
    | (st', Rval vs) =>
      if o = Opapp then
        match do_opapp (REVERSE vs) with
        | some (env', e) =>
          if st'.clock = 0 then (st', Rerr (Rabort Rtimeout_error))
          else evaluate (dec_clock st') env' [e]
        | none => (st', Rerr (Rabort Rtype_error))
      else if o = ThunkOp ForceThunk then
        match dest_thunk (REVERSE vs) st'.refs with
        | BadRef => (st', Rerr (Rabort Rtype_error))
        | NotThunk => (st', Rerr (Rabort Rtype_error))
        | IsThunk Evaluated x => (st', Rval [x])
        | IsThunk NotEvaluated f =>
          match do_opapp [f, Conv none []] with
          | some (env', e) =>
            if st'.clock = 0 then (st', Rerr (Rabort Rtimeout_error))
            else
              match evaluate (dec_clock st') env' [e] with
              | (st2, Rval vs2) =>
                match update_thunk (REVERSE vs) st2.refs vs2 with
                | none => (st2, Rerr (Rabort Rtype_error))
                | some refs => ({ st2 with refs := refs }, Rval vs2)
              | (st2, Rerr e) => (st2, Rerr e)
          | none => (st', Rerr (Rabort Rtype_error))
      else if o = Eval then
        match do_eval_init (REVERSE vs) st'.eval_state with
        | some es => ({ st' with eval_state := some es }, Rval [Conv none []])
        | none =>
          match h1 : fix_clock st' (do_eval_res (REVERSE vs) st') with
          | (st1, Rval (Sum.inl x)) => (st1, Rval [x])
          | (st1, Rval (Sum.inr (env1, decs))) =>
            if st1.clock = 0 then (st1, Rerr (Rabort Rtimeout_error))
            else
              match fix_clock (dec_clock st1) (evaluate_decs (dec_clock st1) env1 decs) with
              | (st2, Rval env2) =>
                match declare_env st2.eval_state (extend_dec_env env2 env1) with
                | some (x, es2) =>
                  ({ st2 with eval_state := reset_env_generation st'.eval_state es2 },
                   Rval [Conv none [x, Litv (StrLit (mlit ""))]])
                | none => (st2, Rerr (Rabort Rtype_error))
              | (st2, Rerr (Rabort a)) => (st2, Rerr (Rabort a))
              | (st2, Rerr e) =>
                ({ st2 with eval_state := reset_env_generation st'.eval_state st2.eval_state }, Rerr e)
          | (st1, Rerr e) => (st1, Rerr e)
      else if o = PtrEq then
        match REVERSE vs with
        | [v1, v2] =>
          match do_eq v1 v2 with
          | Eq_type_error => (st', Rerr (Rabort Rtype_error))
          | Eq_val b =>
            ({ st' with ptr_eq_oracle := UPDATE 0 (shift_seq 1 (st'.ptr_eq_oracle 0)) st'.ptr_eq_oracle },
             Rval [Boolv (b ∧ st'.ptr_eq_oracle 0 0)])
        | _ => (st', Rerr (Rabort Rtype_error))
      else
        match do_app (st'.refs, st'.ffi) o (REVERSE vs) with
        | none => (st', Rerr (Rabort Rtype_error))
        | some ((refs, ffi'), r) => ({ st' with refs := refs, ffi := ffi' }, list_result r)
    | res => res
  | [Log lop e1 e2] =>
    match h : fix_clock st (evaluate st env [e1]) with
    | (st', Rval v1) =>
      match hl : do_log lop (HD v1) e2 with
      | none => (st', Rerr (Rabort Rtype_error))
      | some (Exp e) => evaluate st' env [e]
      | some (Val x) => (st', Rval [x])
    | (st', Rerr v9) => (st', Rerr v9)
  | [If e1 e2 e3] =>
    match h : fix_clock st (evaluate st env [e1]) with
    | (st', Rval x) =>
      match hi : do_if (HD x) e2 e3 with
      | none => (st', Rerr (Rabort Rtype_error))
      | some e => evaluate st' env [e]
    | (st', Rerr v8) => (st', Rerr v8)
  | [Mat e pes] =>
    match h : fix_clock st (evaluate st env [e]) with
    | (st', Rval x) =>
      if can_pmatch_all env.c st'.refs (MAP Prod.fst pes) (HD x) then
        evaluate_match st' env (HD x) pes bind_exn_v
      else (st', Rerr (Rabort Rtype_error))
    | (st', Rerr v8) => (st', Rerr v8)
  | [Let xo e1 e2] =>
    match h : fix_clock st (evaluate st env [e1]) with
    | (st', Rval x) => evaluate st' { env with v := nsOptBind xo (HD x) env.v } [e2]
    | (st', Rerr v8) => (st', Rerr v8)
  | [Letrec funs e] =>
    if ALL_DISTINCT (MAP (fun (x, _y, _z) => x) funs) then
      evaluate st { env with v := build_rec_env funs env env.v } [e]
    else (st, Rerr (Rabort Rtype_error))
  | [Tannot e _] => evaluate st env [e]
  | [Lannot e _] => evaluate st env [e]
  | [Open path e] =>
    match open_dec_env path env with
    | none => (st, Rerr (Rabort Rtype_error))
    | some opened => evaluate st (extend_dec_env opened env) [e]
  | [Assert e sa] =>
    match evaluate st env [e] with
    | (st', Rval x) =>
      if check_shape env.c sa (HD x) then (st', Rval x)
      else (st', Rerr (Rabort Rtype_error))
    | (st', Rerr err) => (st', Rerr err)
termination_by es => (st.clock, sizeOf es)
decreasing_by eval_decr

def evaluate_match {φ : Type} (st : state φ) (env : sem_env v) (x : v) :
    List (pat × exp) → v → state φ × result (List v) v
  | [], err_v => (st, Rerr (Rraise err_v))
  | (p, e) :: pes, err_v =>
    if ALL_DISTINCT (pat_bindings p) then
      match pmatch env.c st.refs p x [] with
      | No_match => evaluate_match st env x pes err_v
      | Match_type_error => (st, Rerr (Rabort Rtype_error))
      | Match env_v' => evaluate st { env with v := nsAppend (alist_to_ns env_v') env.v } [e]
    else (st, Rerr (Rabort Rtype_error))
termination_by pes => (st.clock, sizeOf pes)
decreasing_by eval_decr

def evaluate_decs {φ : Type} (st : state φ) (env : sem_env v) :
    List dec → state φ × result (sem_env v) v
  | [] => (st, Rval { v := nsEmpty, c := nsEmpty })
  | d1 :: d2 :: ds =>
    match h : fix_clock st (evaluate_decs st env [d1]) with
    | (st1, Rval env1) =>
      match evaluate_decs st1 (extend_dec_env env1 env) (d2 :: ds) with
      | (st2, r) => (st2, combine_dec_result env1 r)
    | (st1, Rerr v7) => (st1, Rerr v7)
  | [Dlet _ p e] =>
    if ALL_DISTINCT (pat_bindings p) ∧ check_exp_constructors env.c e then
      match evaluate st env [e] with
      | (st', Rval x) =>
        (st',
         match pmatch env.c st'.refs p (HD x) [] with
         | No_match => Rerr (Rraise bind_exn_v)
         | Match_type_error => Rerr (Rabort Rtype_error)
         | Match new_vals => Rval { v := alist_to_ns new_vals, c := nsEmpty })
      | (st', Rerr err) => (st', Rerr err)
    else (st, Rerr (Rabort Rtype_error))
  | [Dletrec _ funs] =>
    (st,
     if ALL_DISTINCT (MAP (fun (x, _y, _z) => x) funs) ∧
        EVERY (fun (_f, _n, e) => check_exp_constructors env.c e) funs
     then Rval { v := build_rec_env funs env nsEmpty, c := nsEmpty }
     else Rerr (Rabort Rtype_error))
  | [Dtype _ tds] =>
    if EVERY check_dup_ctors tds then
      ({ st with next_type_stamp := st.next_type_stamp + LENGTH tds },
       Rval { v := nsEmpty, c := build_tdefs st.next_type_stamp tds })
    else (st, Rerr (Rabort Rtype_error))
  | [Dtabbrev _ _ _ _] => (st, Rval { v := nsEmpty, c := nsEmpty })
  | [Denv n] =>
    match declare_env st.eval_state env with
    | none => (st, Rerr (Rabort Rtype_error))
    | some (x, es') => ({ st with eval_state := es' }, Rval { v := nsSing n x, c := nsEmpty })
  | [Dexn _ cn ts] =>
    ({ st with next_exn_stamp := st.next_exn_stamp + 1 },
     Rval { v := nsEmpty, c := nsSing cn (LENGTH ts, ExnStamp st.next_exn_stamp) })
  | [Dopen _ path] =>
    match open_dec_env path env with
    | none => (st, Rerr (Rabort Rtype_error))
    | some opened => (st, Rval opened)
  | [Dmod mn ds] =>
    match evaluate_decs st env ds with
    | (st', r) =>
      (st',
       match r with
       | Rval env' => Rval { v := nsLift mn env'.v, c := nsLift mn env'.c }
       | Rerr err => Rerr err)
  | [Dlocal lds ds] =>
    match h : fix_clock st (evaluate_decs st env lds) with
    | (st1, Rval env1) => evaluate_decs st1 (extend_dec_env env1 env) ds
    | (st1, Rerr v7) => (st1, Rerr v7)
termination_by ds => (st.clock, sizeOf ds)
decreasing_by eval_decr
end

/-! Auxiliary clock lemmas (not HOL4 theorems). -/

set_option hygiene false in
macro "clk" : tactic => `(tactic| ((try dsimp only [dec_clock] at *); omega))

mutual
theorem _root_.Aux.eval_clock {φ : Type} (st : state φ) (env : sem_env v) :
    ∀ (es : List exp), (evaluate st env es).1.clock ≤ st.clock
  | [] => by rw [evaluate]; exact Nat.le_refl _
  | e1 :: e2 :: es => by
    rw [evaluate]
    split
    · rename_i st' v1 h
      have hc := Aux.fix_clock_le h
      have ih := Aux.eval_clock st' env (e2 :: es)
      split
      · rename_i h2; rw [h2] at ih; clk
      · rename_i h2; rw [h2] at ih; clk
    · rename_i st' v1 h
      have hc := Aux.fix_clock_le h; clk
  | [Lit l] => by rw [evaluate]; exact Nat.le_refl _
  | [Raise e] => by
    rw [evaluate]
    have ih := Aux.eval_clock st env [e]
    split
    · rename_i h; rw [h] at ih; clk
    · rename_i h; rw [h] at ih; clk
  | [Handle e pes] => by
    rw [evaluate]
    split
    · rename_i st' v7 h; have hc := Aux.fix_clock_le h; clk
    · rename_i st' x h
      have hc := Aux.fix_clock_le h
      split
      · have ih := Aux.eval_match_clock st' env x pes x; clk
      · clk
    · rename_i st' a h; have hc := Aux.fix_clock_le h; clk
  | [Con cn es] => by
    rw [evaluate]
    split
    · have ih := Aux.eval_clock st env (REVERSE es)
      split
      · rename_i h; rw [h] at ih; split <;> clk
      · rename_i h; rw [h] at ih; clk
    · clk
  | [Ident n] => by rw [evaluate]; split <;> clk
  | [Fun x e] => by rw [evaluate]; clk
  | [App o es] => by
    rw [evaluate]
    split
    · rename_i st' vs h
      have hc := Aux.fix_clock_le h
      split
      · split
        · rename_i env' e _
          split
          · clk
          · have ih := Aux.eval_clock (dec_clock st') env' [e]; clk
        · clk
      · split
        · split
          · clk
          · clk
          · clk
          · split
            · rename_i env' e _
              split
              · clk
              · have ih := Aux.eval_clock (dec_clock st') env' [e]
                split
                · rename_i h2; rw [h2] at ih; split <;> clk
                · rename_i h2; rw [h2] at ih; clk
            · clk
        · split
          · split
            · clk
            · split
              · rename_i h1; have hc1 := Aux.fix_clock_le h1; clk
              · rename_i h1
                have hc1 := Aux.fix_clock_le h1
                split
                · clk
                · split
                  · rename_i h2; have hc2 := Aux.fix_clock_le h2; split <;> clk
                  · rename_i h2; have hc2 := Aux.fix_clock_le h2; clk
                  · have hc2 := Aux.fix_clock_le ‹fix_clock _ _ = _›; clk
              · rename_i h1; have hc1 := Aux.fix_clock_le h1; clk
          · split
            · split
              · split <;> clk
              · clk
            · split <;> clk
    · exact Aux.fix_clock_le (s' := (fix_clock st (evaluate st env (REVERSE es))).1)
        (r := (fix_clock st (evaluate st env (REVERSE es))).2) rfl
  | [Log lop e1 e2] => by
    rw [evaluate]
    split
    · rename_i st' v1 h
      have hc := Aux.fix_clock_le h
      split
      · clk
      · have he := Aux.do_log_exp ‹do_log _ _ _ = some (Exp _)›
        rw [he]
        have ih := Aux.eval_clock st' env [e2]; clk
      · clk
    · rename_i st' v1 h
      have hc := Aux.fix_clock_le h; clk
  | [If e1 e2 e3] => by
    rw [evaluate]
    split
    · rename_i st' x h
      have hc := Aux.fix_clock_le h
      split
      · clk
      · rcases Aux.do_if_exp ‹do_if _ _ _ = some _› with he | he
        · rw [he]; have ih := Aux.eval_clock st' env [e2]; clk
        · rw [he]; have ih := Aux.eval_clock st' env [e3]; clk
    · rename_i st' v1 h
      have hc := Aux.fix_clock_le h; clk
  | [Mat e pes] => by
    rw [evaluate]
    split
    · rename_i st' x h
      have hc := Aux.fix_clock_le h
      split
      · have ih := Aux.eval_match_clock st' env (HD x) pes bind_exn_v; clk
      · clk
    · rename_i st' v1 h
      have hc := Aux.fix_clock_le h; clk
  | [Let xo e1 e2] => by
    rw [evaluate]
    split
    · rename_i st' x h
      have hc := Aux.fix_clock_le h
      have ih := Aux.eval_clock st' { env with v := nsOptBind xo (HD x) env.v } [e2]; clk
    · rename_i st' v1 h
      have hc := Aux.fix_clock_le h; clk
  | [Letrec funs e] => by
    rw [evaluate]
    split
    · have ih := Aux.eval_clock st { env with v := build_rec_env funs env env.v } [e]; clk
    · clk
  | [Tannot e t] => by
    rw [evaluate]; exact Aux.eval_clock st env [e]
  | [Lannot e l] => by
    rw [evaluate]; exact Aux.eval_clock st env [e]
  | [Open path e] => by
    rw [evaluate]
    split
    · clk
    · rename_i opened _
      exact Aux.eval_clock st (extend_dec_env opened env) [e]
  | [Assert e sa] => by
    rw [evaluate]
    have ih := Aux.eval_clock st env [e]
    split
    · rename_i h; rw [h] at ih; split <;> clk
    · rename_i h; rw [h] at ih; clk
termination_by es => (st.clock, sizeOf es)
decreasing_by eval_decr

theorem _root_.Aux.eval_match_clock {φ : Type} (st : state φ) (env : sem_env v) (x : v) :
    ∀ (pes : List (pat × exp)) (err_v : v), (evaluate_match st env x pes err_v).1.clock ≤ st.clock
  | [], err_v => by rw [evaluate_match]; exact Nat.le_refl _
  | (p, e) :: pes, err_v => by
    rw [evaluate_match]
    split
    · split
      · have ih := Aux.eval_match_clock st env x pes err_v; clk
      · clk
      · rename_i env_v' _
        exact Aux.eval_clock st { env with v := nsAppend (alist_to_ns env_v') env.v } [e]
    · clk
termination_by pes => (st.clock, sizeOf pes)
decreasing_by eval_decr

theorem _root_.Aux.eval_decs_clock {φ : Type} (st : state φ) (env : sem_env v) :
    ∀ (ds : List dec), (evaluate_decs st env ds).1.clock ≤ st.clock
  | [] => by rw [evaluate_decs]; exact Nat.le_refl _
  | d1 :: d2 :: ds => by
    rw [evaluate_decs]
    split
    · rename_i st1 env1 h
      have hc := Aux.fix_clock_le h
      have ih := Aux.eval_decs_clock st1 (extend_dec_env env1 env) (d2 :: ds)
      split
      rename_i h2; rw [h2] at ih; clk
    · rename_i st1 e h
      have hc := Aux.fix_clock_le h; clk
  | [Dlet l p e] => by
    rw [evaluate_decs]
    split
    · have ih := Aux.eval_clock st env [e]
      split
      · rename_i h; rw [h] at ih; clk
      · rename_i h; rw [h] at ih; clk
    · clk
  | [Dletrec l funs] => by rw [evaluate_decs]; exact Nat.le_refl _
  | [Dtype l tds] => by rw [evaluate_decs]; split <;> clk
  | [Dtabbrev l tvs tn t] => by rw [evaluate_decs]; exact Nat.le_refl _
  | [Denv n] => by rw [evaluate_decs]; split <;> clk
  | [Dexn l cn ts] => by rw [evaluate_decs]; clk
  | [Dopen l path] => by rw [evaluate_decs]; split <;> clk
  | [Dmod mn ds] => by
    rw [evaluate_decs]
    have ih := Aux.eval_decs_clock st env ds
    split
    rename_i h; rw [h] at ih; clk
  | [Dlocal lds ds] => by
    rw [evaluate_decs]
    split
    · rename_i st1 env1 h
      have hc := Aux.fix_clock_le h
      have ih := Aux.eval_decs_clock st1 (extend_dec_env env1 env) ds; clk
    · rename_i st1 e h
      have hc := Aux.fix_clock_le h; clk
termination_by ds => (st.clock, sizeOf ds)
decreasing_by eval_decr
end

/- HOL4: Theorem evaluate_clock:
  (∀(s1:'ffi state) env e r s2.
     evaluate s1 env e = (s2,r) ⇒ s2.clock ≤ s1.clock) ∧
  (∀(s1:'ffi state) env v p v' r s2.
     evaluate_match s1 env v p v' = (s2,r) ⇒ s2.clock ≤ s1.clock) ∧
  (∀(s1:'ffi state) env ds r s2.
     evaluate_decs s1 env ds = (s2,r) ⇒ s2.clock ≤ s1.clock) -/
theorem evaluate_clock {φ : Type} :
    (∀ (s1 : state φ) env e r s2, evaluate s1 env e = (s2, r) → s2.clock ≤ s1.clock) ∧
    (∀ (s1 : state φ) env (x : v) p v' r s2, evaluate_match s1 env x p v' = (s2, r) → s2.clock ≤ s1.clock) ∧
    (∀ (s1 : state φ) env ds r s2, evaluate_decs s1 env ds = (s2, r) → s2.clock ≤ s1.clock) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s1 env e r s2 h
    have := Aux.eval_clock s1 env e; rw [h] at this; exact this
  · intro s1 env x p v' r s2 h
    have := Aux.eval_match_clock s1 env x p v'; rw [h] at this; exact this
  · intro s1 env ds r s2 h
    have := Aux.eval_decs_clock s1 env ds; rw [h] at this; exact this

theorem _root_.Aux.fix_clock_id {α β γ : Type} (s : state α) (x : state β × γ) (h : x.1.clock ≤ s.clock) :
    fix_clock s x = x := by
  obtain ⟨s0, r0⟩ := x
  simp only at h
  simp only [fix_clock, h, if_true]

/- HOL4: Theorem fix_clock_do_eval_res:
   fix_clock s (do_eval_res vs s) = do_eval_res vs s -/
theorem fix_clock_do_eval_res {α : Type} (s : state α) (vs : List v) :
    fix_clock s (do_eval_res vs s) = do_eval_res vs s := by
  apply Aux.fix_clock_id
  unfold do_eval_res
  split
  · exact Nat.le_refl _
  · split
    · split <;> exact Nat.le_refl _
    · exact Nat.le_refl _

theorem _root_.Aux.fix_clock_eval {φ : Type} (s1 : state φ) (env : sem_env v) (e : List exp) :
    fix_clock s1 (evaluate s1 env e) = evaluate s1 env e :=
  Aux.fix_clock_id _ _ (Aux.eval_clock s1 env e)

theorem _root_.Aux.fix_clock_eval_decs {φ : Type} (s1 : state φ) (env : sem_env v) (ds : List dec) :
    fix_clock s1 (evaluate_decs s1 env ds) = evaluate_decs s1 env ds :=
  Aux.fix_clock_id _ _ (Aux.eval_decs_clock s1 env ds)

/- HOL4: Theorem fix_clock_evaluate:
   fix_clock s1 (evaluate s1 env e) = evaluate s1 env e /\
   fix_clock s1 (evaluate_decs s1 env ds) = evaluate_decs s1 env ds -/
theorem fix_clock_evaluate {α : Type} (s1 : state α) (env : sem_env v) (e : List exp) (ds : List dec) :
    fix_clock s1 (evaluate s1 env e) = evaluate s1 env e ∧
    fix_clock s1 (evaluate_decs s1 env ds) = evaluate_decs s1 env ds :=
  ⟨Aux.fix_clock_eval s1 env e, Aux.fix_clock_eval_decs s1 env ds⟩

/- HOL4: Theorem full_evaluate_def[compute] = (derived from evaluate_def); stored statement in hol4/export/evaluate.txt
  (`evaluate.full_evaluate_def`): the equations of evaluate_def above with every
  `fix_clock s (...)` removed, the `case` of the Eval branch ordered NONE/SOME, the Rerr case of
  the Eval/evaluate_decs branch split into `Rerr (Rraise v7)` and `Rerr (Rabort a)`, the PtrEq
  `case REVERSE vs of` split into `[]`, `[v1]`, `[v1; v2]`, `v1::v2::v12::v13`, and the
  evaluate_match and evaluate_decs equations conjoined after the evaluate equations.
  Lean: `Var n` is `Ident n`; variables named `v` are renamed (`v` is the value type);
  `x +++ y` is `extend_dec_env x y`; `(0 =+ f) g` / `g⦇0 ↦ f⦈` is `UPDATE 0 f g`. -/
theorem full_evaluate_def {φ : Type} :
    (∀ (st : state φ) env, evaluate st env [] = (st, Rval [])) ∧
    (∀ (st : state φ) es env e2 e1,
      evaluate st env (e1 :: e2 :: es) =
        match evaluate st env [e1] with
        | (st', Rval v1) =>
          match evaluate st' env (e2 :: es) with
          | (st'', Rval vs) => (st'', Rval (HD v1 :: vs))
          | (st'', Rerr v8) => (st'', Rerr v8)
        | (st', Rerr v10) => (st', Rerr v10)) ∧
    (∀ (st : state φ) l env, evaluate st env [Lit l] = (st, Rval [Litv l])) ∧
    (∀ (st : state φ) env e,
      evaluate st env [Raise e] =
        match evaluate st env [e] with
        | (st', Rval x) => (st', Rerr (Rraise (HD x)))
        | (st', Rerr v8) => (st', Rerr v8)) ∧
    (∀ (st : state φ) pes env e,
      evaluate st env [Handle e pes] =
        match evaluate st env [e] with
        | (st', Rval v7) => (st', Rval v7)
        | (st', Rerr (Rraise x)) =>
          if can_pmatch_all env.c st'.refs (MAP Prod.fst pes) x then evaluate_match st' env x pes x
          else (st', Rerr (Rabort Rtype_error))
        | (st', Rerr (Rabort v12)) => (st', Rerr (Rabort v12))) ∧
    (∀ (st : state φ) es env cn,
      evaluate st env [Con cn es] =
        if do_con_check env.c cn (LENGTH es) then
          match evaluate st env (REVERSE es) with
          | (st', Rval vs) =>
            match build_conv env.c cn (REVERSE vs) with
            | none => (st', Rerr (Rabort Rtype_error))
            | some x => (st', Rval [x])
          | (st', Rerr v8) => (st', Rerr v8)
        else (st, Rerr (Rabort Rtype_error))) ∧
    (∀ (st : state φ) n env,
      evaluate st env [Ident n] =
        match nsLookup env.v n with
        | none => (st, Rerr (Rabort Rtype_error))
        | some x => (st, Rval [x])) ∧
    (∀ x (st : state φ) env e, evaluate st env [Fun x e] = (st, Rval [Closure env x e])) ∧
    (∀ (st : state φ) o es env,
      evaluate st env [App o es] =
        match evaluate st env (REVERSE es) with
        | (st', Rval vs) =>
          if o = Opapp then
            match do_opapp (REVERSE vs) with
            | none => (st', Rerr (Rabort Rtype_error))
            | some (env', e) =>
              if st'.clock = 0 then (st', Rerr (Rabort Rtimeout_error)) else evaluate (dec_clock st') env' [e]
          else if o = ThunkOp ForceThunk then
            match dest_thunk (REVERSE vs) st'.refs with
            | BadRef => (st', Rerr (Rabort Rtype_error))
            | NotThunk => (st', Rerr (Rabort Rtype_error))
            | IsThunk Evaluated x => (st', Rval [x])
            | IsThunk NotEvaluated x =>
              match do_opapp [x, Conv none []] with
              | none => (st', Rerr (Rabort Rtype_error))
              | some (env', e) =>
                if st'.clock = 0 then (st', Rerr (Rabort Rtimeout_error))
                else
                  match evaluate (dec_clock st') env' [e] with
                  | (st2, Rval vs2) =>
                    match update_thunk (REVERSE vs) st2.refs vs2 with
                    | none => (st2, Rerr (Rabort Rtype_error))
                    | some refs => ({ st2 with refs := refs }, Rval vs2)
                  | (st2, Rerr e) => (st2, Rerr e)
          else if o = Eval then
            match do_eval_init (REVERSE vs) st'.eval_state with
            | none =>
              match do_eval_res (REVERSE vs) st' with
              | (st1, Rval (Sum.inl x)) => (st1, Rval [x])
              | (st1, Rval (Sum.inr (env1, decs))) =>
                if st1.clock = 0 then (st1, Rerr (Rabort Rtimeout_error))
                else
                  match evaluate_decs (dec_clock st1) env1 decs with
                  | (st2, Rval env2) =>
                    match declare_env st2.eval_state (extend_dec_env env2 env1) with
                    | none => (st2, Rerr (Rabort Rtype_error))
                    | some (x, es2) =>
                      ({ st2 with eval_state := reset_env_generation st'.eval_state es2 },
                       Rval [Conv none [x, Litv (StrLit (mlit ""))]])
                  | (st2, Rerr (Rraise v7)) =>
                    ({ st2 with eval_state := reset_env_generation st'.eval_state st2.eval_state },
                     Rerr (Rraise v7))
                  | (st2, Rerr (Rabort a)) => (st2, Rerr (Rabort a))
              | (st1, Rerr e) => (st1, Rerr e)
            | some es' => ({ st' with eval_state := some es' }, Rval [Conv none []])
          else if o = PtrEq then
            match REVERSE vs with
            | [] => (st', Rerr (Rabort Rtype_error))
            | [_v1] => (st', Rerr (Rabort Rtype_error))
            | [v1, v2] =>
              match do_eq v1 v2 with
              | Eq_val b =>
                ({ st' with ptr_eq_oracle := UPDATE 0 (shift_seq 1 (st'.ptr_eq_oracle 0)) st'.ptr_eq_oracle },
                 Rval [Boolv (b ∧ st'.ptr_eq_oracle 0 0)])
              | Eq_type_error => (st', Rerr (Rabort Rtype_error))
            | _v1 :: _v2 :: _v12 :: _v13 => (st', Rerr (Rabort Rtype_error))
          else
            match do_app (st'.refs, st'.ffi) o (REVERSE vs) with
            | none => (st', Rerr (Rabort Rtype_error))
            | some ((refs, ffi'), r) => ({ st' with refs := refs, ffi := ffi' }, list_result r)
        | (st', Rerr v17) => (st', Rerr v17)) ∧
    (∀ (st : state φ) lop env e2 e1,
      evaluate st env [Log lop e1 e2] =
        match evaluate st env [e1] with
        | (st', Rval v1) =>
          match do_log lop (HD v1) e2 with
          | none => (st', Rerr (Rabort Rtype_error))
          | some (Exp e) => evaluate st' env [e]
          | some (Val x) => (st', Rval [x])
        | (st', Rerr v9) => (st', Rerr v9)) ∧
    (∀ (st : state φ) env e3 e2 e1,
      evaluate st env [If e1 e2 e3] =
        match evaluate st env [e1] with
        | (st', Rval x) =>
          match do_if (HD x) e2 e3 with
          | none => (st', Rerr (Rabort Rtype_error))
          | some e => evaluate st' env [e]
        | (st', Rerr v8) => (st', Rerr v8)) ∧
    (∀ (st : state φ) pes env e,
      evaluate st env [Mat e pes] =
        match evaluate st env [e] with
        | (st', Rval x) =>
          if can_pmatch_all env.c st'.refs (MAP Prod.fst pes) (HD x) then
            evaluate_match st' env (HD x) pes bind_exn_v
          else (st', Rerr (Rabort Rtype_error))
        | (st', Rerr v8) => (st', Rerr v8)) ∧
    (∀ xo (st : state φ) env e2 e1,
      evaluate st env [Let xo e1 e2] =
        match evaluate st env [e1] with
        | (st', Rval x) => evaluate st' { env with v := nsOptBind xo (HD x) env.v } [e2]
        | (st', Rerr v8) => (st', Rerr v8)) ∧
    (∀ (st : state φ) funs env e,
      evaluate st env [Letrec funs e] =
        if ALL_DISTINCT (MAP (fun (x, _y, _z) => x) funs) then
          evaluate st { env with v := build_rec_env funs env env.v } [e]
        else (st, Rerr (Rabort Rtype_error))) ∧
    (∀ t (st : state φ) env e, evaluate st env [Tannot e t] = evaluate st env [e]) ∧
    (∀ (st : state φ) l env e, evaluate st env [Lannot e l] = evaluate st env [e]) ∧
    (∀ (st : state φ) path env e,
      evaluate st env [Open path e] =
        match open_dec_env path env with
        | none => (st, Rerr (Rabort Rtype_error))
        | some opened => evaluate st (extend_dec_env opened env) [e]) ∧
    (∀ (st : state φ) sa env e,
      evaluate st env [Assert e sa] =
        match evaluate st env [e] with
        | (st', Rval x) =>
          if check_shape env.c sa (HD x) then (st', Rval x) else (st', Rerr (Rabort Rtype_error))
        | (st', Rerr err) => (st', Rerr err)) ∧
    (∀ (x : v) (st : state φ) err_v env, evaluate_match st env x [] err_v = (st, Rerr (Rraise err_v))) ∧
    (∀ (x : v) (st : state φ) pes p err_v env e,
      evaluate_match st env x ((p, e) :: pes) err_v =
        if ALL_DISTINCT (pat_bindings p) then
          match pmatch env.c st.refs p x [] with
          | No_match => evaluate_match st env x pes err_v
          | Match_type_error => (st, Rerr (Rabort Rtype_error))
          | Match env_v' => evaluate st { env with v := nsAppend (alist_to_ns env_v') env.v } [e]
        else (st, Rerr (Rabort Rtype_error))) ∧
    (∀ (st : state φ) env, evaluate_decs st env [] = (st, Rval { v := nsEmpty, c := nsEmpty })) ∧
    (∀ (st : state φ) env ds d2 d1,
      evaluate_decs st env (d1 :: d2 :: ds) =
        match evaluate_decs st env [d1] with
        | (st1, Rval env1) =>
          match evaluate_decs st1 (extend_dec_env env1 env) (d2 :: ds) with
          | (st2, r) => (st2, combine_dec_result env1 r)
        | (st1, Rerr v7) => (st1, Rerr v7)) ∧
    (∀ (st : state φ) p locs env e,
      evaluate_decs st env [Dlet locs p e] =
        if ALL_DISTINCT (pat_bindings p) ∧ check_exp_constructors env.c e then
          match evaluate st env [e] with
          | (st', Rval x) =>
            (st',
             match pmatch env.c st'.refs p (HD x) [] with
             | No_match => Rerr (Rraise bind_exn_v)
             | Match_type_error => Rerr (Rabort Rtype_error)
             | Match new_vals => Rval { v := alist_to_ns new_vals, c := nsEmpty })
          | (st', Rerr err) => (st', Rerr err)
        else (st, Rerr (Rabort Rtype_error))) ∧
    (∀ (st : state φ) locs funs env,
      evaluate_decs st env [Dletrec locs funs] =
        (st,
         if ALL_DISTINCT (MAP (fun (x, _y, _z) => x) funs) ∧
            EVERY (fun (_f, _n, e) => check_exp_constructors env.c e) funs
         then Rval { v := build_rec_env funs env nsEmpty, c := nsEmpty }
         else Rerr (Rabort Rtype_error))) ∧
    (∀ tds (st : state φ) locs env,
      evaluate_decs st env [Dtype locs tds] =
        if EVERY check_dup_ctors tds then
          ({ st with next_type_stamp := st.next_type_stamp + LENGTH tds },
           Rval { v := nsEmpty, c := build_tdefs st.next_type_stamp tds })
        else (st, Rerr (Rabort Rtype_error))) ∧
    (∀ tvs tn t (st : state φ) locs env,
      evaluate_decs st env [Dtabbrev locs tvs tn t] = (st, Rval { v := nsEmpty, c := nsEmpty })) ∧
    (∀ (st : state φ) n env,
      evaluate_decs st env [Denv n] =
        match declare_env st.eval_state env with
        | none => (st, Rerr (Rabort Rtype_error))
        | some (x, es') => ({ st with eval_state := es' }, Rval { v := nsSing n x, c := nsEmpty })) ∧
    (∀ ts (st : state φ) locs env cn,
      evaluate_decs st env [Dexn locs cn ts] =
        ({ st with next_exn_stamp := st.next_exn_stamp + 1 },
         Rval { v := nsEmpty, c := nsSing cn (LENGTH ts, ExnStamp st.next_exn_stamp) })) ∧
    (∀ (st : state φ) path locs env,
      evaluate_decs st env [Dopen locs path] =
        match open_dec_env path env with
        | none => (st, Rerr (Rabort Rtype_error))
        | some opened => (st, Rval opened)) ∧
    (∀ (st : state φ) mn env ds,
      evaluate_decs st env [Dmod mn ds] =
        match evaluate_decs st env ds with
        | (st', r) =>
          (st',
           match r with
           | Rval env' => Rval { v := nsLift mn env'.v, c := nsLift mn env'.c }
           | Rerr err => Rerr err)) ∧
    (∀ (st : state φ) lds env ds,
      evaluate_decs st env [Dlocal lds ds] =
        match evaluate_decs st env lds with
        | (st1, Rval env1) => evaluate_decs st1 (extend_dec_env env1 env) ds
        | (st1, Rerr v7) => (st1, Rerr v7)) := by
  refine ⟨fun st env => by rw [evaluate], ?econs, fun st l env => by rw [evaluate], ?raise, ?handle,
    ?con, fun st n env => by rw [evaluate], fun x st env e => by rw [evaluate], ?app, ?log, ?iff, ?mat,
    ?lett, ?letrec, fun t st env e => by rw [evaluate], fun st l env e => by rw [evaluate], ?opn, ?assert,
    fun x st err_v env => by rw [evaluate_match], ?mcons, fun st env => by rw [evaluate_decs], ?dcons,
    ?dlet, ?dletrec, ?dtype, ?dtabbrev, ?denv, ?dexn, ?dopen, ?dmod, ?dlocal⟩
  case econs =>
    intro st es env e2 e1
    rw [evaluate]
    split
    · rename_i h; rw [Aux.fix_clock_eval] at h; simp only [h]
    · rename_i h; rw [Aux.fix_clock_eval] at h; simp only [h]
  case raise => intro st env e; rw [evaluate]
  case handle =>
    intro st pes env e
    rw [evaluate]
    split
    · rename_i h; rw [Aux.fix_clock_eval] at h; simp only [h]
    · rename_i h; rw [Aux.fix_clock_eval] at h; simp only [h]
    · rename_i h; rw [Aux.fix_clock_eval] at h; simp only [h]
  case con => intro st es env cn; rw [evaluate]
  case app =>
    intro st o es env
    rw [evaluate]
    split
    · rename_i st' vs h; rw [Aux.fix_clock_eval] at h; simp only [h]
      by_cases h1 : o = Opapp
      · simp only [h1, if_true]
        generalize do_opapp (REVERSE vs) = oo
        rcases oo with _ | ⟨env', e⟩ <;> rfl
      · simp only [h1, if_false]
        by_cases h2 : o = ThunkOp ForceThunk
        · simp only [h2, if_true]
          generalize dest_thunk (REVERSE vs) st'.refs = d
          rcases d with _ | _ | ⟨_ | _, f⟩
          · rfl
          · rfl
          · rfl
          · dsimp only
            generalize do_opapp [f, Conv none []] = oo
            rcases oo with _ | ⟨env', e⟩ <;> rfl
        · simp only [h2, if_false]
          by_cases h3 : o = Eval
          · simp only [h3, if_true]
            generalize do_eval_init (REVERSE vs) st'.eval_state = oo
            rcases oo with _ | es'
            · simp only
              split
              · rename_i h4; rw [fix_clock_do_eval_res] at h4; simp only [h4]
              · rename_i h4; rw [fix_clock_do_eval_res] at h4; simp only [h4]
                split
                · rfl
                · simp only [Aux.fix_clock_eval_decs]
                  generalize evaluate_decs (dec_clock _) _ _ = r
                  rcases r with ⟨st2, env2 | (_ | _)⟩
                  · dsimp only
                    generalize declare_env _ _ = oo
                    rcases oo with _ | ⟨x, es2⟩ <;> rfl
                  · rfl
                  · rfl
              · rename_i h4; rw [fix_clock_do_eval_res] at h4; simp only [h4]
            · rfl
          · simp only [h3, if_false]
            by_cases h5 : o = PtrEq
            · simp only [h5, if_true]
              generalize REVERSE vs = l
              rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, d⟩⟩⟩
              · rfl
              · rfl
              · dsimp only
                all_goals (generalize do_eq a b = r; rcases r <;> rfl)
              · rfl
            · simp only [h5, if_false]
    · rename_i hne
      rw [Aux.fix_clock_eval] at hne ⊢
      generalize evaluate st env (REVERSE es) = r at hne ⊢
      rcases r with ⟨st', vs | e⟩
      · exact absurd rfl (hne st' vs)
      · rfl
  case log =>
    intro st lop env e2 e1
    rw [evaluate]
    split
    · rename_i h; rw [Aux.fix_clock_eval] at h; simp only [h]
      split
      · rename_i h; simp only [h]
      · rename_i h; simp only [h]
      · rename_i h; simp only [h]
    · rename_i h; rw [Aux.fix_clock_eval] at h; simp only [h]
  case iff =>
    intro st env e3 e2 e1
    rw [evaluate]
    split
    · rename_i h; rw [Aux.fix_clock_eval] at h; simp only [h]
      split
      · rename_i h; simp only [h]
      · rename_i h; simp only [h]
    · rename_i h; rw [Aux.fix_clock_eval] at h; simp only [h]
  case mat =>
    intro st pes env e
    rw [evaluate]
    split
    · rename_i h; rw [Aux.fix_clock_eval] at h; simp only [h]
    · rename_i h; rw [Aux.fix_clock_eval] at h; simp only [h]
  case lett =>
    intro xo st env e2 e1
    rw [evaluate]
    split
    · rename_i h; rw [Aux.fix_clock_eval] at h; simp only [h]
    · rename_i h; rw [Aux.fix_clock_eval] at h; simp only [h]
  case letrec => intro st funs env e; rw [evaluate]
  case opn => intro st path env e; rw [evaluate]
  case assert => intro st sa env e; rw [evaluate]
  case mcons => intro x st pes p err_v env e; rw [evaluate_match]
  case dcons =>
    intro st env ds d2 d1
    rw [evaluate_decs]
    split
    · rename_i h; rw [Aux.fix_clock_eval_decs] at h; simp only [h]
    · rename_i h; rw [Aux.fix_clock_eval_decs] at h; simp only [h]
  case dlet => intro st p locs env e; rw [evaluate_decs]
  case dletrec => intro st locs funs env; rw [evaluate_decs]
  case dtype => intro tds st locs env; rw [evaluate_decs]
  case dtabbrev => intro tvs tn t st locs env; rw [evaluate_decs]
  case denv => intro st n env; rw [evaluate_decs]
  case dexn => intro ts st locs env cn; rw [evaluate_decs]
  case dopen => intro st path locs env; rw [evaluate_decs]
  case dmod => intro st mn env ds; rw [evaluate_decs]
  case dlocal =>
    intro st lds env ds
    rw [evaluate_decs]
    split
    · rename_i h; rw [Aux.fix_clock_eval_decs] at h; simp only [h]
    · rename_i h; rw [Aux.fix_clock_eval_decs] at h; simp only [h]

/- HOL4: Theorem full_evaluate_ind = (derived from evaluate_ind); stored statement (hol4/export/evaluate.txt):
  ⊢ ∀P0 P1 P2.
    (∀st env. P0 st env []) ∧
    (∀st env e1 e2 es.
       (∀st' v3 v1. evaluate st env [e1] = (st',v3) ∧ v3 = Rval v1 ⇒ P0 st' env (e2::es)) ∧ P0 st env [e1] ⇒
       P0 st env (e1::e2::es)) ∧ (∀st env l. P0 st env [Lit l]) ∧ (∀st env e. P0 st env [e] ⇒ P0 st env [Raise e]) ∧
    (∀st env e pes.
       (∀st' v2 v4 v.
          evaluate st env [e] = (st',v2) ∧ v2 = Rerr v4 ∧ v4 = Rraise v ∧ can_pmatch_all env.c st'.refs (MAP FST pes) v ⇒
          P1 st' env v pes v) ∧ P0 st env [e] ⇒
       P0 st env [Handle e pes]) ∧
    (∀st env cn es. (do_con_check env.c cn (LENGTH es) ⇒ P0 st env (REVERSE es)) ⇒ P0 st env [Con cn es]) ∧
    (∀st env n. P0 st env [Var n]) ∧ (∀st env x e. P0 st env [Fun x e]) ∧
    (∀st env op es.
       (∀st' v11 vs v env' e.
          evaluate st env (REVERSE es) = (st',v11) ∧ v11 = Rval vs ∧ op = Opapp ∧ do_opapp (REVERSE vs) = SOME v ∧
          v = (env',e) ∧ st'.clock ≠ 0 ⇒
          P0 (dec_clock st') env' [e]) ∧
       (∀st' v11 vs st1 v3 v5 v9 env1 decs.
          evaluate st env (REVERSE es) = (st',v11) ∧ v11 = Rval vs ∧ op ≠ Opapp ∧ op ≠ ThunkOp ForceThunk ∧ op = Eval ∧
          do_eval_init (REVERSE vs) st'.eval_state = NONE ∧ do_eval_res (REVERSE vs) st' = (st1,v3) ∧ v3 = Rval v5 ∧
          v5 = INR v9 ∧ v9 = (env1,decs) ∧ st1.clock ≠ 0 ⇒
          P2 (dec_clock st1) env1 decs) ∧
       (∀st' v11 vs v2 v v' env' e.
          evaluate st env (REVERSE es) = (st',v11) ∧ v11 = Rval vs ∧ op ≠ Opapp ∧ op = ThunkOp ForceThunk ∧
          dest_thunk (REVERSE vs) st'.refs = IsThunk v2 v ∧ v2 = NotEvaluated ∧ do_opapp [v; Conv NONE []] = SOME v' ∧
          v' = (env',e) ∧ st'.clock ≠ 0 ⇒
          P0 (dec_clock st') env' [e]) ∧ P0 st env (REVERSE es) ⇒
       P0 st env [App op es]) ∧
    (∀st env lop e1 e2.
       (∀st' v3 v1 v1' e.
          evaluate st env [e1] = (st',v3) ∧ v3 = Rval v1 ∧ do_log lop (HD v1) e2 = SOME v1' ∧ v1' = Exp e ⇒
          P0 st' env [e]) ∧ P0 st env [e1] ⇒
       P0 st env [Log lop e1 e2]) ∧
    (∀st env e1 e2 e3.
       (∀st' v2 v e. evaluate st env [e1] = (st',v2) ∧ v2 = Rval v ∧ do_if (HD v) e2 e3 = SOME e ⇒ P0 st' env [e]) ∧
       P0 st env [e1] ⇒
       P0 st env [If e1 e2 e3]) ∧
    (∀st env e pes.
       (∀st' v2 v.
          evaluate st env [e] = (st',v2) ∧ v2 = Rval v ∧ can_pmatch_all env.c st'.refs (MAP FST pes) (HD v) ⇒
          P1 st' env (HD v) pes bind_exn_v) ∧ P0 st env [e] ⇒
       P0 st env [Mat e pes]) ∧
    (∀st env xo e1 e2.
       (∀st' v2 v. evaluate st env [e1] = (st',v2) ∧ v2 = Rval v ⇒ P0 st' (env with v := nsOptBind xo (HD v) env.v) [e2]) ∧
       P0 st env [e1] ⇒
       P0 st env [Let xo e1 e2]) ∧
    (∀st env funs e.
       (ALL_DISTINCT (MAP (λ(x,y,z). x) funs) ⇒ P0 st (env with v := build_rec_env funs env env.v) [e]) ⇒
       P0 st env [Letrec funs e]) ∧ (∀st env e t. P0 st env [e] ⇒ P0 st env [Tannot e t]) ∧
    (∀st env e l. P0 st env [e] ⇒ P0 st env [Lannot e l]) ∧
    (∀st env path e.
       (∀opened. open_dec_env path env = SOME opened ⇒ P0 st (opened +++ env) [e]) ⇒ P0 st env [Open path e]) ∧
    (∀st env e sa. P0 st env [e] ⇒ P0 st env [Assert e sa]) ∧ (∀st env v err_v. P1 st env v [] err_v) ∧
    (∀st env v p e pes err_v.
       (∀env_v'.
          ALL_DISTINCT (pat_bindings p) ∧ pmatch env.c st.refs p v [] = Match env_v' ⇒
          P0 st (env with v := nsAppend (alist_to_ns env_v') env.v) [e]) ∧
       (ALL_DISTINCT (pat_bindings p) ∧ pmatch env.c st.refs p v [] = No_match ⇒ P1 st env v pes err_v) ⇒
       P1 st env v ((p,e)::pes) err_v) ∧ (∀st env. P2 st env []) ∧
    (∀st env d1 d2 ds.
       (∀st1 v1 env1. evaluate_decs st env [d1] = (st1,v1) ∧ v1 = Rval env1 ⇒ P2 st1 (env1 +++ env) (d2::ds)) ∧
       P2 st env [d1] ⇒
       P2 st env (d1::d2::ds)) ∧
    (∀st env locs p e.
       (ALL_DISTINCT (pat_bindings p) ∧ check_exp_constructors env.c e ⇒ P0 st env [e]) ⇒ P2 st env [Dlet locs p e]) ∧
    (∀st env locs funs. P2 st env [Dletrec locs funs]) ∧ (∀st env locs tds. P2 st env [Dtype locs tds]) ∧
    (∀st env locs tvs tn t. P2 st env [Dtabbrev locs tvs tn t]) ∧ (∀st env n. P2 st env [Denv n]) ∧
    (∀st env locs cn ts. P2 st env [Dexn locs cn ts]) ∧ (∀st env locs path. P2 st env [Dopen locs path]) ∧
    (∀st env mn ds. P2 st env ds ⇒ P2 st env [Dmod mn ds]) ∧
    (∀st env lds ds.
       (∀st1 v1 env1. evaluate_decs st env lds = (st1,v1) ∧ v1 = Rval env1 ⇒ P2 st1 (env1 +++ env) ds) ∧ P2 st env lds ⇒
       P2 st env [Dlocal lds ds]) ⇒
    (∀v0 v1 v2. P0 v0 v1 v2) ∧ (∀v0 v1 v2 v3 v4. P1 v0 v1 v2 v3 v4) ∧ ∀v0 v1 v2. P2 v0 v1 v2
  Lean: bound variables named `v` are renamed to `x`/`y`; `op` is `o`; `Var` is `Ident`. -/
theorem full_evaluate_ind {φ : Type} :
    ∀ (P0 : state φ → sem_env v → List exp → Prop)
      (P1 : state φ → sem_env v → v → List (pat × exp) → v → Prop)
      (P2 : state φ → sem_env v → List dec → Prop),
    (∀ st env, P0 st env []) ∧
    (∀ st env e1 e2 es,
       (∀ st' v3 v1, evaluate st env [e1] = (st', v3) ∧ v3 = Rval v1 → P0 st' env (e2 :: es)) ∧ P0 st env [e1] →
       P0 st env (e1 :: e2 :: es)) ∧
    (∀ st env l, P0 st env [Lit l]) ∧
    (∀ st env e, P0 st env [e] → P0 st env [Raise e]) ∧
    (∀ st env e pes,
       (∀ st' v2 v4 x,
          evaluate st env [e] = (st', v2) ∧ v2 = Rerr v4 ∧ v4 = Rraise x ∧
            can_pmatch_all env.c st'.refs (MAP Prod.fst pes) x →
          P1 st' env x pes x) ∧ P0 st env [e] →
       P0 st env [Handle e pes]) ∧
    (∀ st env cn es, (do_con_check env.c cn (LENGTH es) → P0 st env (REVERSE es)) → P0 st env [Con cn es]) ∧
    (∀ st env n, P0 st env [Ident n]) ∧
    (∀ st env x e, P0 st env [Fun x e]) ∧
    (∀ st env o es,
       (∀ st' v11 vs y env' e,
          evaluate st env (REVERSE es) = (st', v11) ∧ v11 = Rval vs ∧ o = Opapp ∧
            do_opapp (REVERSE vs) = some y ∧ y = (env', e) ∧ st'.clock ≠ 0 →
          P0 (dec_clock st') env' [e]) ∧
       (∀ st' v11 vs st1 v3 v5 v9 env1 decs,
          evaluate st env (REVERSE es) = (st', v11) ∧ v11 = Rval vs ∧ o ≠ Opapp ∧ o ≠ ThunkOp ForceThunk ∧
            o = Eval ∧ do_eval_init (REVERSE vs) st'.eval_state = none ∧
            do_eval_res (REVERSE vs) st' = (st1, v3) ∧ v3 = Rval v5 ∧ v5 = Sum.inr v9 ∧
            v9 = (env1, decs) ∧ st1.clock ≠ 0 →
          P2 (dec_clock st1) env1 decs) ∧
       (∀ st' v11 vs v2 y y' env' e,
          evaluate st env (REVERSE es) = (st', v11) ∧ v11 = Rval vs ∧ o ≠ Opapp ∧ o = ThunkOp ForceThunk ∧
            dest_thunk (REVERSE vs) st'.refs = IsThunk v2 y ∧ v2 = NotEvaluated ∧
            do_opapp [y, Conv none []] = some y' ∧ y' = (env', e) ∧ st'.clock ≠ 0 →
          P0 (dec_clock st') env' [e]) ∧ P0 st env (REVERSE es) →
       P0 st env [App o es]) ∧
    (∀ st env lop e1 e2,
       (∀ st' v3 v1 v1' e,
          evaluate st env [e1] = (st', v3) ∧ v3 = Rval v1 ∧ do_log lop (HD v1) e2 = some v1' ∧ v1' = Exp e →
          P0 st' env [e]) ∧ P0 st env [e1] →
       P0 st env [Log lop e1 e2]) ∧
    (∀ st env e1 e2 e3,
       (∀ st' v2 x e,
          evaluate st env [e1] = (st', v2) ∧ v2 = Rval x ∧ do_if (HD x) e2 e3 = some e → P0 st' env [e]) ∧
       P0 st env [e1] →
       P0 st env [If e1 e2 e3]) ∧
    (∀ st env e pes,
       (∀ st' v2 x,
          evaluate st env [e] = (st', v2) ∧ v2 = Rval x ∧
            can_pmatch_all env.c st'.refs (MAP Prod.fst pes) (HD x) →
          P1 st' env (HD x) pes bind_exn_v) ∧ P0 st env [e] →
       P0 st env [Mat e pes]) ∧
    (∀ st env xo e1 e2,
       (∀ st' v2 x,
          evaluate st env [e1] = (st', v2) ∧ v2 = Rval x →
          P0 st' { env with v := nsOptBind xo (HD x) env.v } [e2]) ∧
       P0 st env [e1] →
       P0 st env [Let xo e1 e2]) ∧
    (∀ st env funs e,
       (ALL_DISTINCT (MAP (fun (x, _y, _z) => x) funs) →
          P0 st { env with v := build_rec_env funs env env.v } [e]) →
       P0 st env [Letrec funs e]) ∧
    (∀ st env e t, P0 st env [e] → P0 st env [Tannot e t]) ∧
    (∀ st env e l, P0 st env [e] → P0 st env [Lannot e l]) ∧
    (∀ st env path e,
       (∀ opened, open_dec_env path env = some opened → P0 st (extend_dec_env opened env) [e]) →
       P0 st env [Open path e]) ∧
    (∀ st env e sa, P0 st env [e] → P0 st env [Assert e sa]) ∧
    (∀ st env x err_v, P1 st env x [] err_v) ∧
    (∀ st env x p e pes err_v,
       (∀ env_v',
          ALL_DISTINCT (pat_bindings p) ∧ pmatch env.c st.refs p x [] = Match env_v' →
          P0 st { env with v := nsAppend (alist_to_ns env_v') env.v } [e]) ∧
       (ALL_DISTINCT (pat_bindings p) ∧ pmatch env.c st.refs p x [] = No_match → P1 st env x pes err_v) →
       P1 st env x ((p, e) :: pes) err_v) ∧
    (∀ st env, P2 st env []) ∧
    (∀ st env d1 d2 ds,
       (∀ st1 v1 env1,
          evaluate_decs st env [d1] = (st1, v1) ∧ v1 = Rval env1 → P2 st1 (extend_dec_env env1 env) (d2 :: ds)) ∧
       P2 st env [d1] →
       P2 st env (d1 :: d2 :: ds)) ∧
    (∀ st env locs p e,
       (ALL_DISTINCT (pat_bindings p) ∧ check_exp_constructors env.c e → P0 st env [e]) →
       P2 st env [Dlet locs p e]) ∧
    (∀ st env locs funs, P2 st env [Dletrec locs funs]) ∧
    (∀ st env locs tds, P2 st env [Dtype locs tds]) ∧
    (∀ st env locs tvs tn t, P2 st env [Dtabbrev locs tvs tn t]) ∧
    (∀ st env n, P2 st env [Denv n]) ∧
    (∀ st env locs cn ts, P2 st env [Dexn locs cn ts]) ∧
    (∀ st env locs path, P2 st env [Dopen locs path]) ∧
    (∀ st env mn ds, P2 st env ds → P2 st env [Dmod mn ds]) ∧
    (∀ st env lds ds,
       (∀ st1 v1 env1,
          evaluate_decs st env lds = (st1, v1) ∧ v1 = Rval env1 → P2 st1 (extend_dec_env env1 env) ds) ∧
       P2 st env lds →
       P2 st env [Dlocal lds ds]) →
    (∀ v0 v1 v2, P0 v0 v1 v2) ∧ (∀ v0 v1 v2 v3 v4, P1 v0 v1 v2 v3 v4) ∧ ∀ v0 v1 v2, P2 v0 v1 v2 := by
  intro P0 P1 P2 H
  obtain ⟨hnil, hcons, hlit, hraise, hhandle, hcon, hvar, hfun, happ, hlog, hif, hmat, hlet, hletrec,
    htannot, hlannot, hopen, hassert, hmnil, hmcons, hdnil, hdcons, hdlet, hdletrec, hdtype, hdtabbrev,
    hdenv, hdexn, hdopen, hdmod, hdlocal⟩ := H
  have ec := (@evaluate_clock φ).1
  have mc := (@evaluate_clock φ).2.2
  have main : ∀ (n k : Nat) (st : state φ) (env : sem_env v), st.clock = n →
      (∀ es : List exp, sizeOf es = k → P0 st env es) ∧
      (∀ x pes err, sizeOf pes = k → P1 st env x pes err) ∧
      (∀ ds : List dec, sizeOf ds = k → P2 st env ds) := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n IHn =>
    intro k
    induction k using Nat.strongRecOn with
    | _ k IHk =>
    intro st env hst
    subst hst
    have IH0 : ∀ (st' : state φ) env' (es' : List exp), st'.clock ≤ st.clock →
        (st'.clock < st.clock ∨ sizeOf es' < k) → P0 st' env' es' := by
      intro st' env' es' hle hlt
      rcases Nat.lt_or_eq_of_le hle with h | h
      · exact (IHn st'.clock h (sizeOf es') st' env' rfl).1 es' rfl
      · rcases hlt with h' | h'
        · omega
        · exact (IHk (sizeOf es') h' st' env' h).1 es' rfl
    have IH1 : ∀ (st' : state φ) env' x pes' err, st'.clock ≤ st.clock →
        (st'.clock < st.clock ∨ sizeOf pes' < k) → P1 st' env' x pes' err := by
      intro st' env' x pes' err hle hlt
      rcases Nat.lt_or_eq_of_le hle with h | h
      · exact (IHn st'.clock h (sizeOf pes') st' env' rfl).2.1 x pes' err rfl
      · rcases hlt with h' | h'
        · omega
        · exact (IHk (sizeOf pes') h' st' env' h).2.1 x pes' err rfl
    have IH2 : ∀ (st' : state φ) env' (ds' : List dec), st'.clock ≤ st.clock →
        (st'.clock < st.clock ∨ sizeOf ds' < k) → P2 st' env' ds' := by
      intro st' env' ds' hle hlt
      rcases Nat.lt_or_eq_of_le hle with h | h
      · exact (IHn st'.clock h (sizeOf ds') st' env' rfl).2.2 ds' rfl
      · rcases hlt with h' | h'
        · omega
        · exact (IHk (sizeOf ds') h' st' env' h).2.2 ds' rfl
    refine ⟨?_, ?_, ?_⟩
    · intro es hk
      subst hk
      cases es with
      | nil => exact hnil st env
      | cons e1 t =>
        cases t with
        | cons e2 es =>
          apply hcons
          refine ⟨?_, ?_⟩
          · intro st' v3 v1 ⟨h, _⟩
            exact IH0 st' env (e2 :: es) (ec _ _ _ _ _ h) (Or.inr (by simp; omega))
          · have := Aux.list_sizeOf_pos es
            exact IH0 st env [e1] (Nat.le_refl _) (Or.inr (by simp; omega))
        | nil =>
          cases e1 with
          | Raise e => exact hraise st env e (IH0 st env [e] (Nat.le_refl _) (Or.inr (by simp)))
          | Handle e pes =>
            apply hhandle
            refine ⟨?_, IH0 st env [e] (Nat.le_refl _) (Or.inr (by simp; omega))⟩
            intro st' v2 v4 x ⟨h, _, _, _⟩
            exact IH1 st' env x pes x (ec _ _ _ _ _ h) (Or.inr (by simp; omega))
          | Lit l => exact hlit st env l
          | Con cn es =>
            apply hcon
            intro _
            exact IH0 st env (REVERSE es) (Nat.le_refl _)
              (Or.inr (by simp only [REVERSE, Aux.sizeOf_reverse]; simp; omega))
          | Ident n => exact hvar st env n
          | Fun x e => exact hfun st env x e
          | App o es =>
            have hsz : sizeOf (REVERSE es) < sizeOf [App o es] := by
              simp only [REVERSE, Aux.sizeOf_reverse]; simp; omega
            apply happ
            refine ⟨?_, ?_, ?_, IH0 st env (REVERSE es) (Nat.le_refl _) (Or.inr hsz)⟩
            · intro st' v11 vs y env' e ⟨h, _, _, _, _, hc0⟩
              have := ec _ _ _ _ _ h
              exact IH0 _ env' [e] (by simp only [Aux.dec_clock_clock]; omega)
                (Or.inl (by simp only [Aux.dec_clock_clock]; omega))
            · intro st' v11 vs st1 v3 v5 v9 env1 decs ⟨h, hv, _, _, _, _, hd, _, _, _, hc0⟩
              have h1 := ec _ _ _ _ _ h
              have h2 : st1.clock ≤ st'.clock := by
                have := fix_clock_do_eval_res st' (REVERSE vs)
                rw [hd] at this
                exact Aux.fix_clock_le this
              exact IH2 _ env1 decs (by simp only [Aux.dec_clock_clock]; omega)
                (Or.inl (by simp only [Aux.dec_clock_clock]; omega))
            · intro st' v11 vs v2 y y' env' e ⟨h, _, _, _, _, _, _, _, hc0⟩
              have := ec _ _ _ _ _ h
              exact IH0 _ env' [e] (by simp only [Aux.dec_clock_clock]; omega)
                (Or.inl (by simp only [Aux.dec_clock_clock]; omega))
          | Log lop e1 e2 =>
            apply hlog
            refine ⟨?_, IH0 st env [e1] (Nat.le_refl _) (Or.inr (by simp; omega))⟩
            intro st' v3 v1 v1' e ⟨h, _, hl, hv⟩
            subst hv
            have he := Aux.do_log_exp hl
            subst he
            exact IH0 st' env [e] (ec _ _ _ _ _ h) (Or.inr (by simp; omega))
          | If e1 e2 e3 =>
            apply hif
            refine ⟨?_, IH0 st env [e1] (Nat.le_refl _) (Or.inr (by simp; omega))⟩
            intro st' v2 x e ⟨h, _, hi⟩
            rcases Aux.do_if_exp hi with he | he <;> subst he <;>
              exact IH0 st' env [_] (ec _ _ _ _ _ h) (Or.inr (by simp; omega))
          | Mat e pes =>
            apply hmat
            refine ⟨?_, IH0 st env [e] (Nat.le_refl _) (Or.inr (by simp; omega))⟩
            intro st' v2 x ⟨h, _, _⟩
            exact IH1 st' env _ pes _ (ec _ _ _ _ _ h) (Or.inr (by simp; omega))
          | Let xo e1 e2 =>
            apply hlet
            refine ⟨?_, IH0 st env [e1] (Nat.le_refl _) (Or.inr (by simp; omega))⟩
            intro st' v2 x ⟨h, _⟩
            exact IH0 st' _ [e2] (ec _ _ _ _ _ h) (Or.inr (by simp; omega))
          | Letrec funs e =>
            apply hletrec
            intro _
            exact IH0 st _ [e] (Nat.le_refl _) (Or.inr (by simp; omega))
          | Tannot e t => exact htannot st env e t (IH0 st env [e] (Nat.le_refl _) (Or.inr (by simp; omega)))
          | Lannot e l => exact hlannot st env e l (IH0 st env [e] (Nat.le_refl _) (Or.inr (by simp; omega)))
          | Open path e =>
            apply hopen
            intro opened _
            exact IH0 st _ [e] (Nat.le_refl _) (Or.inr (by simp; omega))
          | Assert e sa => exact hassert st env e sa (IH0 st env [e] (Nat.le_refl _) (Or.inr (by simp; omega)))
    · intro x pes err hk
      subst hk
      cases pes with
      | nil => exact hmnil st env x err
      | cons pe pes =>
        obtain ⟨p, e⟩ := pe
        apply hmcons
        have hp := Aux.list_sizeOf_pos pes
        refine ⟨?_, ?_⟩
        · intro env_v' _
          exact IH0 st _ [e] (Nat.le_refl _) (Or.inr (by simp; omega))
        · intro _
          exact IH1 st env x pes err (Nat.le_refl _) (Or.inr (by simp; omega))
    · intro ds hk
      subst hk
      cases ds with
      | nil => exact hdnil st env
      | cons d1 t =>
        cases t with
        | cons d2 ds =>
          apply hdcons
          refine ⟨?_, ?_⟩
          · intro st1 v1 env1 ⟨h, _⟩
            exact IH2 st1 _ (d2 :: ds) (mc _ _ _ _ _ h) (Or.inr (by simp; omega))
          · have := Aux.list_sizeOf_pos ds
            exact IH2 st env [d1] (Nat.le_refl _) (Or.inr (by simp; omega))
        | nil =>
          cases d1 with
          | Dlet locs p e =>
            apply hdlet
            intro _
            exact IH0 st env [e] (Nat.le_refl _) (Or.inr (by simp; omega))
          | Dletrec locs funs => exact hdletrec st env locs funs
          | Dtype locs tds => exact hdtype st env locs tds
          | Dtabbrev locs tvs tn t => exact hdtabbrev st env locs tvs tn t
          | Dexn locs cn ts => exact hdexn st env locs cn ts
          | Dmod mn ds => exact hdmod st env mn ds (IH2 st env ds (Nat.le_refl _) (Or.inr (by simp; omega)))
          | Dlocal lds ds =>
            apply hdlocal
            refine ⟨?_, IH2 st env lds (Nat.le_refl _) (Or.inr (by simp; omega))⟩
            intro st1 v1 env1 ⟨h, _⟩
            exact IH2 st1 _ ds (mc _ _ _ _ _ h) (Or.inr (by simp; omega))
          | Denv n => exact hdenv st env n
          | Dopen locs path => exact hdopen st env locs path
  refine ⟨?_, ?_, ?_⟩
  · intro st env es; exact (main _ _ st env rfl).1 es rfl
  · intro st env x pes err; exact (main _ _ st env rfl).2.1 x pes err rfl
  · intro st env ds; exact (main _ _ st env rfl).2.2 ds rfl

/- HOL4: Theorem evaluate_def[allow_rebind] = (derived: the conjuncts of full_evaluate_def whose
  left-hand side is an `evaluate` or `evaluate_match` application); stored statement in
  hol4/export/evaluate.txt (`evaluate.evaluate_def`): exactly the evaluate and evaluate_match
  equations of full_evaluate_def above, in the same order.
  Lean: same renamings as full_evaluate_def. -/
theorem evaluate_def {φ : Type} :
    (∀ (st : state φ) env, evaluate st env [] = (st, Rval [])) ∧
    (∀ (st : state φ) es env e2 e1,
      evaluate st env (e1 :: e2 :: es) =
        match evaluate st env [e1] with
        | (st', Rval v1) =>
          match evaluate st' env (e2 :: es) with
          | (st'', Rval vs) => (st'', Rval (HD v1 :: vs))
          | (st'', Rerr v8) => (st'', Rerr v8)
        | (st', Rerr v10) => (st', Rerr v10)) ∧
    (∀ (st : state φ) l env, evaluate st env [Lit l] = (st, Rval [Litv l])) ∧
    (∀ (st : state φ) env e,
      evaluate st env [Raise e] =
        match evaluate st env [e] with
        | (st', Rval x) => (st', Rerr (Rraise (HD x)))
        | (st', Rerr v8) => (st', Rerr v8)) ∧
    (∀ (st : state φ) pes env e,
      evaluate st env [Handle e pes] =
        match evaluate st env [e] with
        | (st', Rval v7) => (st', Rval v7)
        | (st', Rerr (Rraise x)) =>
          if can_pmatch_all env.c st'.refs (MAP Prod.fst pes) x then evaluate_match st' env x pes x
          else (st', Rerr (Rabort Rtype_error))
        | (st', Rerr (Rabort v12)) => (st', Rerr (Rabort v12))) ∧
    (∀ (st : state φ) es env cn,
      evaluate st env [Con cn es] =
        if do_con_check env.c cn (LENGTH es) then
          match evaluate st env (REVERSE es) with
          | (st', Rval vs) =>
            match build_conv env.c cn (REVERSE vs) with
            | none => (st', Rerr (Rabort Rtype_error))
            | some x => (st', Rval [x])
          | (st', Rerr v8) => (st', Rerr v8)
        else (st, Rerr (Rabort Rtype_error))) ∧
    (∀ (st : state φ) n env,
      evaluate st env [Ident n] =
        match nsLookup env.v n with
        | none => (st, Rerr (Rabort Rtype_error))
        | some x => (st, Rval [x])) ∧
    (∀ x (st : state φ) env e, evaluate st env [Fun x e] = (st, Rval [Closure env x e])) ∧
    (∀ (st : state φ) o es env,
      evaluate st env [App o es] =
        match evaluate st env (REVERSE es) with
        | (st', Rval vs) =>
          if o = Opapp then
            match do_opapp (REVERSE vs) with
            | none => (st', Rerr (Rabort Rtype_error))
            | some (env', e) =>
              if st'.clock = 0 then (st', Rerr (Rabort Rtimeout_error)) else evaluate (dec_clock st') env' [e]
          else if o = ThunkOp ForceThunk then
            match dest_thunk (REVERSE vs) st'.refs with
            | BadRef => (st', Rerr (Rabort Rtype_error))
            | NotThunk => (st', Rerr (Rabort Rtype_error))
            | IsThunk Evaluated x => (st', Rval [x])
            | IsThunk NotEvaluated x =>
              match do_opapp [x, Conv none []] with
              | none => (st', Rerr (Rabort Rtype_error))
              | some (env', e) =>
                if st'.clock = 0 then (st', Rerr (Rabort Rtimeout_error))
                else
                  match evaluate (dec_clock st') env' [e] with
                  | (st2, Rval vs2) =>
                    match update_thunk (REVERSE vs) st2.refs vs2 with
                    | none => (st2, Rerr (Rabort Rtype_error))
                    | some refs => ({ st2 with refs := refs }, Rval vs2)
                  | (st2, Rerr e) => (st2, Rerr e)
          else if o = Eval then
            match do_eval_init (REVERSE vs) st'.eval_state with
            | none =>
              match do_eval_res (REVERSE vs) st' with
              | (st1, Rval (Sum.inl x)) => (st1, Rval [x])
              | (st1, Rval (Sum.inr (env1, decs))) =>
                if st1.clock = 0 then (st1, Rerr (Rabort Rtimeout_error))
                else
                  match evaluate_decs (dec_clock st1) env1 decs with
                  | (st2, Rval env2) =>
                    match declare_env st2.eval_state (extend_dec_env env2 env1) with
                    | none => (st2, Rerr (Rabort Rtype_error))
                    | some (x, es2) =>
                      ({ st2 with eval_state := reset_env_generation st'.eval_state es2 },
                       Rval [Conv none [x, Litv (StrLit (mlit ""))]])
                  | (st2, Rerr (Rraise v7)) =>
                    ({ st2 with eval_state := reset_env_generation st'.eval_state st2.eval_state },
                     Rerr (Rraise v7))
                  | (st2, Rerr (Rabort a)) => (st2, Rerr (Rabort a))
              | (st1, Rerr e) => (st1, Rerr e)
            | some es' => ({ st' with eval_state := some es' }, Rval [Conv none []])
          else if o = PtrEq then
            match REVERSE vs with
            | [] => (st', Rerr (Rabort Rtype_error))
            | [_v1] => (st', Rerr (Rabort Rtype_error))
            | [v1, v2] =>
              match do_eq v1 v2 with
              | Eq_val b =>
                ({ st' with ptr_eq_oracle := UPDATE 0 (shift_seq 1 (st'.ptr_eq_oracle 0)) st'.ptr_eq_oracle },
                 Rval [Boolv (b ∧ st'.ptr_eq_oracle 0 0)])
              | Eq_type_error => (st', Rerr (Rabort Rtype_error))
            | _v1 :: _v2 :: _v12 :: _v13 => (st', Rerr (Rabort Rtype_error))
          else
            match do_app (st'.refs, st'.ffi) o (REVERSE vs) with
            | none => (st', Rerr (Rabort Rtype_error))
            | some ((refs, ffi'), r) => ({ st' with refs := refs, ffi := ffi' }, list_result r)
        | (st', Rerr v17) => (st', Rerr v17)) ∧
    (∀ (st : state φ) lop env e2 e1,
      evaluate st env [Log lop e1 e2] =
        match evaluate st env [e1] with
        | (st', Rval v1) =>
          match do_log lop (HD v1) e2 with
          | none => (st', Rerr (Rabort Rtype_error))
          | some (Exp e) => evaluate st' env [e]
          | some (Val x) => (st', Rval [x])
        | (st', Rerr v9) => (st', Rerr v9)) ∧
    (∀ (st : state φ) env e3 e2 e1,
      evaluate st env [If e1 e2 e3] =
        match evaluate st env [e1] with
        | (st', Rval x) =>
          match do_if (HD x) e2 e3 with
          | none => (st', Rerr (Rabort Rtype_error))
          | some e => evaluate st' env [e]
        | (st', Rerr v8) => (st', Rerr v8)) ∧
    (∀ (st : state φ) pes env e,
      evaluate st env [Mat e pes] =
        match evaluate st env [e] with
        | (st', Rval x) =>
          if can_pmatch_all env.c st'.refs (MAP Prod.fst pes) (HD x) then
            evaluate_match st' env (HD x) pes bind_exn_v
          else (st', Rerr (Rabort Rtype_error))
        | (st', Rerr v8) => (st', Rerr v8)) ∧
    (∀ xo (st : state φ) env e2 e1,
      evaluate st env [Let xo e1 e2] =
        match evaluate st env [e1] with
        | (st', Rval x) => evaluate st' { env with v := nsOptBind xo (HD x) env.v } [e2]
        | (st', Rerr v8) => (st', Rerr v8)) ∧
    (∀ (st : state φ) funs env e,
      evaluate st env [Letrec funs e] =
        if ALL_DISTINCT (MAP (fun (x, _y, _z) => x) funs) then
          evaluate st { env with v := build_rec_env funs env env.v } [e]
        else (st, Rerr (Rabort Rtype_error))) ∧
    (∀ t (st : state φ) env e, evaluate st env [Tannot e t] = evaluate st env [e]) ∧
    (∀ (st : state φ) l env e, evaluate st env [Lannot e l] = evaluate st env [e]) ∧
    (∀ (st : state φ) path env e,
      evaluate st env [Open path e] =
        match open_dec_env path env with
        | none => (st, Rerr (Rabort Rtype_error))
        | some opened => evaluate st (extend_dec_env opened env) [e]) ∧
    (∀ (st : state φ) sa env e,
      evaluate st env [Assert e sa] =
        match evaluate st env [e] with
        | (st', Rval x) =>
          if check_shape env.c sa (HD x) then (st', Rval x) else (st', Rerr (Rabort Rtype_error))
        | (st', Rerr err) => (st', Rerr err)) ∧
    (∀ (x : v) (st : state φ) err_v env, evaluate_match st env x [] err_v = (st, Rerr (Rraise err_v))) ∧
    (∀ (x : v) (st : state φ) pes p err_v env e,
      evaluate_match st env x ((p, e) :: pes) err_v =
        if ALL_DISTINCT (pat_bindings p) then
          match pmatch env.c st.refs p x [] with
          | No_match => evaluate_match st env x pes err_v
          | Match_type_error => (st, Rerr (Rabort Rtype_error))
          | Match env_v' => evaluate st { env with v := nsAppend (alist_to_ns env_v') env.v } [e]
        else (st, Rerr (Rabort Rtype_error))) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, _⟩ :=
    @full_evaluate_def φ
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20⟩

/- HOL4: Theorem evaluate_match_def = (derived: the evaluate_match conjuncts of
  full_evaluate_def); stored statement:
  ⊢ (∀v st err_v env. evaluate_match st env v [] err_v = (st,Rerr (Rraise err_v))) ∧
  ∀v st pes p err_v env e.
    evaluate_match st env v ((p,e)::pes) err_v =
    if ALL_DISTINCT (pat_bindings p) then
      case pmatch env.c st.refs p v [] of
        No_match => evaluate_match st env v pes err_v
      | Match_type_error => (st,Rerr (Rabort Rtype_error))
      | Match env_v' => evaluate st (env with v := nsAppend (alist_to_ns env_v') env.v) [e]
    else (st,Rerr (Rabort Rtype_error)) -/
theorem evaluate_match_def {φ : Type} :
    (∀ (x : v) (st : state φ) err_v env, evaluate_match st env x [] err_v = (st, Rerr (Rraise err_v))) ∧
    ∀ (x : v) (st : state φ) pes p err_v env e,
      evaluate_match st env x ((p, e) :: pes) err_v =
        if ALL_DISTINCT (pat_bindings p) then
          match pmatch env.c st.refs p x [] with
          | No_match => evaluate_match st env x pes err_v
          | Match_type_error => (st, Rerr (Rabort Rtype_error))
          | Match env_v' => evaluate st { env with v := nsAppend (alist_to_ns env_v') env.v } [e]
        else (st, Rerr (Rabort Rtype_error)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, a19, a20, _⟩ := @full_evaluate_def φ
  exact ⟨a19, a20⟩

/- HOL4: Theorem evaluate_decs_def = (derived: the evaluate_decs conjuncts of
  full_evaluate_def); stored statement in hol4/export/evaluate.txt (`evaluate.evaluate_decs_def`):
  exactly the evaluate_decs equations of full_evaluate_def above, in the same order. -/
theorem evaluate_decs_def {φ : Type} :
    (∀ (st : state φ) env, evaluate_decs st env [] = (st, Rval { v := nsEmpty, c := nsEmpty })) ∧
    (∀ (st : state φ) env ds d2 d1,
      evaluate_decs st env (d1 :: d2 :: ds) =
        match evaluate_decs st env [d1] with
        | (st1, Rval env1) =>
          match evaluate_decs st1 (extend_dec_env env1 env) (d2 :: ds) with
          | (st2, r) => (st2, combine_dec_result env1 r)
        | (st1, Rerr v7) => (st1, Rerr v7)) ∧
    (∀ (st : state φ) p locs env e,
      evaluate_decs st env [Dlet locs p e] =
        if ALL_DISTINCT (pat_bindings p) ∧ check_exp_constructors env.c e then
          match evaluate st env [e] with
          | (st', Rval x) =>
            (st',
             match pmatch env.c st'.refs p (HD x) [] with
             | No_match => Rerr (Rraise bind_exn_v)
             | Match_type_error => Rerr (Rabort Rtype_error)
             | Match new_vals => Rval { v := alist_to_ns new_vals, c := nsEmpty })
          | (st', Rerr err) => (st', Rerr err)
        else (st, Rerr (Rabort Rtype_error))) ∧
    (∀ (st : state φ) locs funs env,
      evaluate_decs st env [Dletrec locs funs] =
        (st,
         if ALL_DISTINCT (MAP (fun (x, _y, _z) => x) funs) ∧
            EVERY (fun (_f, _n, e) => check_exp_constructors env.c e) funs
         then Rval { v := build_rec_env funs env nsEmpty, c := nsEmpty }
         else Rerr (Rabort Rtype_error))) ∧
    (∀ tds (st : state φ) locs env,
      evaluate_decs st env [Dtype locs tds] =
        if EVERY check_dup_ctors tds then
          ({ st with next_type_stamp := st.next_type_stamp + LENGTH tds },
           Rval { v := nsEmpty, c := build_tdefs st.next_type_stamp tds })
        else (st, Rerr (Rabort Rtype_error))) ∧
    (∀ tvs tn t (st : state φ) locs env,
      evaluate_decs st env [Dtabbrev locs tvs tn t] = (st, Rval { v := nsEmpty, c := nsEmpty })) ∧
    (∀ (st : state φ) n env,
      evaluate_decs st env [Denv n] =
        match declare_env st.eval_state env with
        | none => (st, Rerr (Rabort Rtype_error))
        | some (x, es') => ({ st with eval_state := es' }, Rval { v := nsSing n x, c := nsEmpty })) ∧
    (∀ ts (st : state φ) locs env cn,
      evaluate_decs st env [Dexn locs cn ts] =
        ({ st with next_exn_stamp := st.next_exn_stamp + 1 },
         Rval { v := nsEmpty, c := nsSing cn (LENGTH ts, ExnStamp st.next_exn_stamp) })) ∧
    (∀ (st : state φ) path locs env,
      evaluate_decs st env [Dopen locs path] =
        match open_dec_env path env with
        | none => (st, Rerr (Rabort Rtype_error))
        | some opened => (st, Rval opened)) ∧
    (∀ (st : state φ) mn env ds,
      evaluate_decs st env [Dmod mn ds] =
        match evaluate_decs st env ds with
        | (st', r) =>
          (st',
           match r with
           | Rval env' => Rval { v := nsLift mn env'.v, c := nsLift mn env'.c }
           | Rerr err => Rerr err)) ∧
    (∀ (st : state φ) lds env ds,
      evaluate_decs st env [Dlocal lds ds] =
        match evaluate_decs st env lds with
        | (st1, Rval env1) => evaluate_decs st1 (extend_dec_env env1 env) ds
        | (st1, Rerr v7) => (st1, Rerr v7)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rest⟩ := @full_evaluate_def φ
  exact rest

/- HOL4: Theorem evaluate_ind[allow_rebind] = (derived from full_evaluate_ind); stored statement:
  ⊢ ∀P1 P2.
    (∀st env. P1 st env []) ∧
    (∀st env e1 e2 es.
       (∀st' v1. evaluate st env [e1] = (st',Rval v1) ⇒ P1 st' env (e2::es)) ∧ P1 st env [e1] ⇒ P1 st env (e1::e2::es)) ∧
    (∀st env l. P1 st env [Lit l]) ∧ (∀st env e. P1 st env [e] ⇒ P1 st env [Raise e]) ∧
    (∀st env e pes.
       (∀st' v.
          evaluate st env [e] = (st',Rerr (Rraise v)) ∧ can_pmatch_all env.c st'.refs (MAP FST pes) v ⇒
          P2 st' env v pes v) ∧ P1 st env [e] ⇒
       P1 st env [Handle e pes]) ∧
    (∀st env cn es. (do_con_check env.c cn (LENGTH es) ⇒ P1 st env (REVERSE es)) ⇒ P1 st env [Con cn es]) ∧
    (∀st env n. P1 st env [Var n]) ∧ (∀st env x e. P1 st env [Fun x e]) ∧
    (∀st env op es.
       (∀st' vs env' e.
          evaluate st env (REVERSE es) = (st',Rval vs) ∧ op = Opapp ∧ do_opapp (REVERSE vs) = SOME (env',e) ∧
          st'.clock ≠ 0 ⇒
          P1 (dec_clock st') env' [e]) ∧
       (∀st' vs v env' e.
          evaluate st env (REVERSE es) = (st',Rval vs) ∧ op ≠ Opapp ∧ op = ThunkOp ForceThunk ∧
          dest_thunk (REVERSE vs) st'.refs = IsThunk NotEvaluated v ∧ do_opapp [v; Conv NONE []] = SOME (env',e) ∧
          st'.clock ≠ 0 ⇒
          P1 (dec_clock st') env' [e]) ∧ P1 st env (REVERSE es) ⇒
       P1 st env [App op es]) ∧
    (∀st env lop e1 e2.
       (∀st' v1 e. evaluate st env [e1] = (st',Rval v1) ∧ do_log lop (HD v1) e2 = SOME (Exp e) ⇒ P1 st' env [e]) ∧
       P1 st env [e1] ⇒
       P1 st env [Log lop e1 e2]) ∧
    (∀st env e1 e2 e3.
       (∀st' v e. evaluate st env [e1] = (st',Rval v) ∧ do_if (HD v) e2 e3 = SOME e ⇒ P1 st' env [e]) ∧ P1 st env [e1] ⇒
       P1 st env [If e1 e2 e3]) ∧
    (∀st env e pes.
       (∀st' v.
          evaluate st env [e] = (st',Rval v) ∧ can_pmatch_all env.c st'.refs (MAP FST pes) (HD v) ⇒
          P2 st' env (HD v) pes bind_exn_v) ∧ P1 st env [e] ⇒
       P1 st env [Mat e pes]) ∧
    (∀st env xo e1 e2.
       (∀st' v. evaluate st env [e1] = (st',Rval v) ⇒ P1 st' (env with v := nsOptBind xo (HD v) env.v) [e2]) ∧
       P1 st env [e1] ⇒
       P1 st env [Let xo e1 e2]) ∧
    (∀st env funs e.
       (ALL_DISTINCT (MAP (λ(x,y,z). x) funs) ⇒ P1 st (env with v := build_rec_env funs env env.v) [e]) ⇒
       P1 st env [Letrec funs e]) ∧ (∀st env e t. P1 st env [e] ⇒ P1 st env [Tannot e t]) ∧
    (∀st env e l. P1 st env [e] ⇒ P1 st env [Lannot e l]) ∧
    (∀st env path e.
       (∀opened. open_dec_env path env = SOME opened ⇒ P1 st (opened +++ env) [e]) ⇒ P1 st env [Open path e]) ∧
    (∀st env e sa. P1 st env [e] ⇒ P1 st env [Assert e sa]) ∧ (∀st env v err_v. P2 st env v [] err_v) ∧
    (∀st env v p e pes err_v.
       (∀env_v'.
          ALL_DISTINCT (pat_bindings p) ∧ pmatch env.c st.refs p v [] = Match env_v' ⇒
          P1 st (env with v := nsAppend (alist_to_ns env_v') env.v) [e]) ∧
       (ALL_DISTINCT (pat_bindings p) ∧ pmatch env.c st.refs p v [] = No_match ⇒ P2 st env v pes err_v) ⇒
       P2 st env v ((p,e)::pes) err_v) ⇒
    (∀v0 v1 v2. P1 v0 v1 v2) ∧ ∀v0 v1 v2 v3 v4. P2 v0 v1 v2 v3 v4 -/
theorem evaluate_ind {φ : Type} :
    ∀ (P1 : state φ → sem_env v → List exp → Prop)
      (P2 : state φ → sem_env v → v → List (pat × exp) → v → Prop),
    (∀ st env, P1 st env []) ∧
    (∀ st env e1 e2 es,
       (∀ st' v1, evaluate st env [e1] = (st', Rval v1) → P1 st' env (e2 :: es)) ∧ P1 st env [e1] →
       P1 st env (e1 :: e2 :: es)) ∧
    (∀ st env l, P1 st env [Lit l]) ∧
    (∀ st env e, P1 st env [e] → P1 st env [Raise e]) ∧
    (∀ st env e pes,
       (∀ st' x,
          evaluate st env [e] = (st', Rerr (Rraise x)) ∧ can_pmatch_all env.c st'.refs (MAP Prod.fst pes) x →
          P2 st' env x pes x) ∧ P1 st env [e] →
       P1 st env [Handle e pes]) ∧
    (∀ st env cn es, (do_con_check env.c cn (LENGTH es) → P1 st env (REVERSE es)) → P1 st env [Con cn es]) ∧
    (∀ st env n, P1 st env [Ident n]) ∧
    (∀ st env x e, P1 st env [Fun x e]) ∧
    (∀ st env o es,
       (∀ st' vs env' e,
          evaluate st env (REVERSE es) = (st', Rval vs) ∧ o = Opapp ∧
            do_opapp (REVERSE vs) = some (env', e) ∧ st'.clock ≠ 0 →
          P1 (dec_clock st') env' [e]) ∧
       (∀ st' vs x env' e,
          evaluate st env (REVERSE es) = (st', Rval vs) ∧ o ≠ Opapp ∧ o = ThunkOp ForceThunk ∧
            dest_thunk (REVERSE vs) st'.refs = IsThunk NotEvaluated x ∧
            do_opapp [x, Conv none []] = some (env', e) ∧ st'.clock ≠ 0 →
          P1 (dec_clock st') env' [e]) ∧ P1 st env (REVERSE es) →
       P1 st env [App o es]) ∧
    (∀ st env lop e1 e2,
       (∀ st' v1 e,
          evaluate st env [e1] = (st', Rval v1) ∧ do_log lop (HD v1) e2 = some (Exp e) → P1 st' env [e]) ∧
       P1 st env [e1] →
       P1 st env [Log lop e1 e2]) ∧
    (∀ st env e1 e2 e3,
       (∀ st' x e, evaluate st env [e1] = (st', Rval x) ∧ do_if (HD x) e2 e3 = some e → P1 st' env [e]) ∧
       P1 st env [e1] →
       P1 st env [If e1 e2 e3]) ∧
    (∀ st env e pes,
       (∀ st' x,
          evaluate st env [e] = (st', Rval x) ∧ can_pmatch_all env.c st'.refs (MAP Prod.fst pes) (HD x) →
          P2 st' env (HD x) pes bind_exn_v) ∧ P1 st env [e] →
       P1 st env [Mat e pes]) ∧
    (∀ st env xo e1 e2,
       (∀ st' x, evaluate st env [e1] = (st', Rval x) → P1 st' { env with v := nsOptBind xo (HD x) env.v } [e2]) ∧
       P1 st env [e1] →
       P1 st env [Let xo e1 e2]) ∧
    (∀ st env funs e,
       (ALL_DISTINCT (MAP (fun (x, _y, _z) => x) funs) →
          P1 st { env with v := build_rec_env funs env env.v } [e]) →
       P1 st env [Letrec funs e]) ∧
    (∀ st env e t, P1 st env [e] → P1 st env [Tannot e t]) ∧
    (∀ st env e l, P1 st env [e] → P1 st env [Lannot e l]) ∧
    (∀ st env path e,
       (∀ opened, open_dec_env path env = some opened → P1 st (extend_dec_env opened env) [e]) →
       P1 st env [Open path e]) ∧
    (∀ st env e sa, P1 st env [e] → P1 st env [Assert e sa]) ∧
    (∀ st env x err_v, P2 st env x [] err_v) ∧
    (∀ st env x p e pes err_v,
       (∀ env_v',
          ALL_DISTINCT (pat_bindings p) ∧ pmatch env.c st.refs p x [] = Match env_v' →
          P1 st { env with v := nsAppend (alist_to_ns env_v') env.v } [e]) ∧
       (ALL_DISTINCT (pat_bindings p) ∧ pmatch env.c st.refs p x [] = No_match → P2 st env x pes err_v) →
       P2 st env x ((p, e) :: pes) err_v) →
    (∀ v0 v1 v2, P1 v0 v1 v2) ∧ ∀ v0 v1 v2 v3 v4, P2 v0 v1 v2 v3 v4 := by
  intro P1 P2 H
  obtain ⟨hnil, hcons, hlit, hraise, hhandle, hcon, hvar, hfun, happ, hlog, hif, hmat, hlet, hletrec,
    htannot, hlannot, hopen, hassert, hmnil, hmcons⟩ := H
  obtain ⟨a, b, _⟩ := full_evaluate_ind P1 P2 (fun _ _ _ => True)
    ⟨hnil,
     fun st env e1 e2 es ⟨h1, h2⟩ => hcons st env e1 e2 es ⟨fun st' v1 h => h1 st' _ v1 ⟨h, rfl⟩, h2⟩,
     hlit, hraise,
     fun st env e pes ⟨h1, h2⟩ =>
       hhandle st env e pes ⟨fun st' x ⟨h, hc⟩ => h1 st' _ _ x ⟨h, rfl, rfl, hc⟩, h2⟩,
     hcon, hvar, hfun,
     fun st env o es ⟨h1, _, h3, h4⟩ =>
       happ st env o es
         ⟨fun st' vs env' e ⟨h, ho, hd, hc⟩ => h1 st' _ vs _ env' e ⟨h, rfl, ho, hd, rfl, hc⟩,
          fun st' vs x env' e ⟨h, ho1, ho2, hd, hdo, hc⟩ =>
            h3 st' _ vs _ x _ env' e ⟨h, rfl, ho1, ho2, hd, rfl, hdo, rfl, hc⟩, h4⟩,
     fun st env lop e1 e2 ⟨h1, h2⟩ =>
       hlog st env lop e1 e2 ⟨fun st' v1 e ⟨h, hd⟩ => h1 st' _ v1 _ e ⟨h, rfl, hd, rfl⟩, h2⟩,
     fun st env e1 e2 e3 ⟨h1, h2⟩ =>
       hif st env e1 e2 e3 ⟨fun st' x e ⟨h, hd⟩ => h1 st' _ x e ⟨h, rfl, hd⟩, h2⟩,
     fun st env e pes ⟨h1, h2⟩ =>
       hmat st env e pes ⟨fun st' x ⟨h, hc⟩ => h1 st' _ x ⟨h, rfl, hc⟩, h2⟩,
     fun st env xo e1 e2 ⟨h1, h2⟩ =>
       hlet st env xo e1 e2 ⟨fun st' x h => h1 st' _ x ⟨h, rfl⟩, h2⟩,
     hletrec, htannot, hlannot, hopen, hassert, hmnil, hmcons,
     by intros; trivial, by intros; trivial, by intros; trivial, by intros; trivial,
     by intros; trivial, by intros; trivial, by intros; trivial, by intros; trivial,
     by intros; trivial, by intros; trivial, by intros; trivial⟩
  exact ⟨a, b⟩

/- HOL4: Theorem evaluate_match_ind = (derived from full_evaluate_ind); stored statement:
  ⊢ ∀P2.
    (∀st env v err_v. P2 st env v [] err_v) ∧
    (∀st env v p e pes err_v.
       (ALL_DISTINCT (pat_bindings p) ∧ pmatch env.c st.refs p v [] = No_match ⇒ P2 st env v pes err_v) ⇒
       P2 st env v ((p,e)::pes) err_v) ⇒
    ∀v0 v1 v2 v3 v4. P2 v0 v1 v2 v3 v4 -/
theorem evaluate_match_ind {φ : Type} :
    ∀ (P2 : state φ → sem_env v → v → List (pat × exp) → v → Prop),
    (∀ st env x err_v, P2 st env x [] err_v) ∧
    (∀ st env x p e pes err_v,
       (ALL_DISTINCT (pat_bindings p) ∧ pmatch env.c st.refs p x [] = No_match → P2 st env x pes err_v) →
       P2 st env x ((p, e) :: pes) err_v) →
    ∀ v0 v1 v2 v3 v4, P2 v0 v1 v2 v3 v4 := by
  intro P2 ⟨hmnil, hmcons⟩
  obtain ⟨_, b, _⟩ := full_evaluate_ind (fun _ _ _ => True) P2 (fun _ _ _ => True)
    ⟨by intros; trivial, by intros; trivial, by intros; trivial, by intros; trivial,
     by intros; trivial, by intros; trivial, by intros; trivial, by intros; trivial,
     by intros; trivial, by intros; trivial, by intros; trivial, by intros; trivial,
     by intros; trivial, by intros; trivial, by intros; trivial, by intros; trivial,
     by intros; trivial, by intros; trivial,
     hmnil, fun st env x p e pes err ⟨_, h2⟩ => hmcons st env x p e pes err h2,
     by intros; trivial, by intros; trivial, by intros; trivial, by intros; trivial,
     by intros; trivial, by intros; trivial, by intros; trivial, by intros; trivial,
     by intros; trivial, by intros; trivial, by intros; trivial⟩
  exact b

/- HOL4: Theorem evaluate_decs_ind = (derived from full_evaluate_ind); stored statement:
  ⊢ ∀P. (∀st env. P st env []) ∧
      (∀st env d1 d2 ds.
         (∀st1 env1. evaluate_decs st env [d1] = (st1,Rval env1) ⇒ P st1 (env1 +++ env) (d2::ds)) ∧ P st env [d1] ⇒
         P st env (d1::d2::ds)) ∧ (∀st env locs p e. P st env [Dlet locs p e]) ∧
      (∀st env locs funs. P st env [Dletrec locs funs]) ∧ (∀st env locs tds. P st env [Dtype locs tds]) ∧
      (∀st env locs tvs tn t. P st env [Dtabbrev locs tvs tn t]) ∧ (∀st env n. P st env [Denv n]) ∧
      (∀st env locs cn ts. P st env [Dexn locs cn ts]) ∧ (∀st env locs path. P st env [Dopen locs path]) ∧
      (∀st env mn ds. P st env ds ⇒ P st env [Dmod mn ds]) ∧
      (∀st env lds ds.
         (∀st1 env1. evaluate_decs st env lds = (st1,Rval env1) ⇒ P st1 (env1 +++ env) ds) ∧ P st env lds ⇒
         P st env [Dlocal lds ds]) ⇒
      ∀v0 v1 v2. P v0 v1 v2 -/
theorem evaluate_decs_ind {φ : Type} :
    ∀ (P : state φ → sem_env v → List dec → Prop),
    (∀ st env, P st env []) ∧
    (∀ st env d1 d2 ds,
       (∀ st1 env1, evaluate_decs st env [d1] = (st1, Rval env1) → P st1 (extend_dec_env env1 env) (d2 :: ds)) ∧
       P st env [d1] →
       P st env (d1 :: d2 :: ds)) ∧
    (∀ st env locs p e, P st env [Dlet locs p e]) ∧
    (∀ st env locs funs, P st env [Dletrec locs funs]) ∧
    (∀ st env locs tds, P st env [Dtype locs tds]) ∧
    (∀ st env locs tvs tn t, P st env [Dtabbrev locs tvs tn t]) ∧
    (∀ st env n, P st env [Denv n]) ∧
    (∀ st env locs cn ts, P st env [Dexn locs cn ts]) ∧
    (∀ st env locs path, P st env [Dopen locs path]) ∧
    (∀ st env mn ds, P st env ds → P st env [Dmod mn ds]) ∧
    (∀ st env lds ds,
       (∀ st1 env1, evaluate_decs st env lds = (st1, Rval env1) → P st1 (extend_dec_env env1 env) ds) ∧
       P st env lds →
       P st env [Dlocal lds ds]) →
    ∀ v0 v1 v2, P v0 v1 v2 := by
  intro P ⟨hdnil, hdcons, hdlet, hdletrec, hdtype, hdtabbrev, hdenv, hdexn, hdopen, hdmod, hdlocal⟩
  obtain ⟨_, _, c⟩ := full_evaluate_ind (fun _ _ _ => True) (fun _ _ _ _ _ => True) P
    ⟨by intros; trivial, by intros; trivial, by intros; trivial, by intros; trivial,
     by intros; trivial, by intros; trivial, by intros; trivial, by intros; trivial,
     by intros; trivial, by intros; trivial, by intros; trivial, by intros; trivial,
     by intros; trivial, by intros; trivial, by intros; trivial, by intros; trivial,
     by intros; trivial, by intros; trivial,
     by intros; trivial, by intros; trivial,
     hdnil,
     fun st env d1 d2 ds ⟨h1, h2⟩ => hdcons st env d1 d2 ds ⟨fun st1 env1 h => h1 st1 _ env1 ⟨h, rfl⟩, h2⟩,
     fun st env locs p e _ => hdlet st env locs p e,
     hdletrec, hdtype, hdtabbrev, hdenv, hdexn, hdopen, hdmod,
     fun st env lds ds ⟨h1, h2⟩ => hdlocal st env lds ds ⟨fun st1 env1 h => h1 st1 _ env1 ⟨h, rfl⟩, h2⟩⟩
  exact c

end evaluate

end
