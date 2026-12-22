import CakeML.Semantics.AltSemantics.Proofs.BigClock
import CakeML.Prelude.StateTransformer

noncomputable section
open Classical

namespace interp
open HOL ast semanticPrimitives «namespace» bigStep

/- HOL4: evaluate T env st e (run_eval env e st) -/
def run_eval (env : sem_env v) (e : exp) (st : state φ) : state φ × result v v :=
  letI : Nonempty (state φ) := ⟨st⟩
  SELECT (evaluate True env st e)

/- HOL4: evaluate_list T env st es (run_eval_list env es st) -/
def run_eval_list (env : sem_env v) (es : List exp) (st : state φ) : state φ × result (List v) v :=
  letI : Nonempty (state φ) := ⟨st⟩
  SELECT (evaluate_list True env st es)

/- HOL4: evaluate_match T env st v pes err_v (run_eval_match env v pes err_v st) -/
def run_eval_match (env : sem_env v) (value : v) (pes : List (pat × exp)) (err_v : v)
    (st : state φ) : state φ × result v v :=
  letI : Nonempty (state φ) := ⟨st⟩
  SELECT (evaluate_match True env st value pes err_v)

/- HOL4: Type M = ``:'ffi state -> 'ffi state # ('a, v) result`` -/
abbrev M (α φ : Type) := state φ → state φ × result α v

/- HOL4: (result_bind : (α,'ffi) M -> (α -> (β,'ffi) M) -> (β,'ffi) M) x f =
  λs.
    case x s of
      (s, Rval v) => f v s
    | (s, Rerr err) => (s, Rerr err) -/
def result_bind (x : M α φ) (f : α → M β φ) : M β φ := fun s =>
  match x s with
  | (s', .Rval a) => f a s'
  | (s', .Rerr err) => (s', .Rerr err)

/- HOL4: result_return x = λs. (s, Rval x) -/
def result_return (x : α) (s : σ) : σ × result α β := (s, .Rval x)

/- HOL4: result_raise err = \s. (s, Rerr err) -/
def result_raise (err : error_result β) (s : σ) : σ × result α β := (s, .Rerr err)

/- HOL4: (get_store : ('ffi state,'ffi) M) = (\s. (s, Rval s)) -/
def get_store : M (state φ) φ := fun s => (s, .Rval s)

/- HOL4: (set_store : 'ffi state -> (unit,'ffi) M) s = \s'. (s, Rval ()) -/
def set_store (s : state φ) : M Unit φ := fun _ => (s, .Rval ())

/- HOL4: (dec_clock : (unit,'ffi) M) =
    (\s. if s.clock = 0 then (s, Rerr (Rabort Rtimeout_error))
                        else (s with clock := s.clock - 1, Rval ())) -/
def dec_clock : M Unit φ := fun s =>
  if s.clock = 0 then (s, .Rerr (.Rabort .Rtimeout_error))
  else ({s with clock := s.clock - 1}, .Rval ())

mutual

/- HOL4: (run_eval_dec env ^st (Dlet _ p e) =
   if ALL_DISTINCT (pat_bindings p) ∧
      check_exp_constructors env.c e then
     case run_eval env e st of
     | (st', Rval v) =>
         (case pmatch env.c st'.refs p v [] of
          | Match env' => (st', Rval <| v := alist_to_ns env'; c := nsEmpty |>)
          | No_match => (st', Rerr (Rraise bind_exn_v))
          | Match_type_error => (st', Rerr (Rabort Rtype_error)))
     | (st', Rerr e) => (st', Rerr e)
   else
     (st, Rerr (Rabort Rtype_error))) ∧
  (run_eval_dec env ^st (Dletrec _ funs) =
   if ALL_DISTINCT (MAP FST funs) ∧
      EVERY (λ(_,_,e). check_exp_constructors env.c e) funs then
     (st, Rval <| v := build_rec_env funs env nsEmpty; c := nsEmpty |>)
   else
     (st, Rerr (Rabort Rtype_error))) ∧
  (run_eval_dec env ^st (Dtype _ tds) =
   if EVERY check_dup_ctors tds then
     (st with next_type_stamp := st.next_type_stamp + LENGTH tds,
      Rval <| v := nsEmpty; c := build_tdefs st.next_type_stamp tds |>)
   else
     (st, Rerr (Rabort Rtype_error))) ∧
  (run_eval_dec env ^st (Denv n) =
   case declare_env st.eval_state env of
   | NONE => (st, Rerr (Rabort Rtype_error))
   | SOME (x, es') => (( st with<| eval_state := es' |>),
                       Rval <| v := (nsSing n x); c := nsEmpty |>)) ∧
  (run_eval_dec env ^st (Dtabbrev _ tvs tn t) =
   (st, Rval <| v := nsEmpty; c := nsEmpty |>)) ∧
  (run_eval_dec env ^st (Dexn _ cn ts) =
   (st with next_exn_stamp := st.next_exn_stamp + 1,
    Rval <| v := nsEmpty; c := nsSing cn (LENGTH ts, ExnStamp st.next_exn_stamp) |>)) ∧
  (run_eval_dec env st (Dopen locs path) =
   case open_dec_env path env of
     NONE => (st, Rerr (Rabort Rtype_error))
   | SOME opened => (st, Rval opened)) ∧
  (run_eval_dec env st (Dmod mn ds) =
   case run_eval_decs env st ds of
     (st', Rval env') =>
       (st',  Rval <| v := nsLift mn env'.v; c := nsLift mn env'.c |>)
   | (st', Rerr err) =>
       (st', Rerr err)) ∧
  (run_eval_dec env st (Dlocal lds ds) =
   case run_eval_decs env st lds of
     (st', Rval env') =>
       (run_eval_decs (extend_dec_env env' env) st' ds)
   | (st', Rerr err) => (st', Rerr err)) -/
def run_eval_dec (env : sem_env v) (st : state φ) : dec → state φ × result (sem_env v) v
  | .Dlet _ p e =>
    if ALL_DISTINCT (pat_bindings p) ∧ check_exp_constructors env.c e then
      match run_eval env e st with
      | (st', .Rval value) =>
        match pmatch env.c st'.refs p value [] with
        | .Match bindings => (st', .Rval ⟨alist_to_ns bindings, nsEmpty⟩)
        | .No_match => (st', .Rerr (.Rraise bind_exn_v))
        | .Match_type_error => (st', .Rerr (.Rabort .Rtype_error))
      | (st', .Rerr err) => (st', .Rerr err)
    else (st, .Rerr (.Rabort .Rtype_error))
  | .Dletrec _ funs =>
    if ALL_DISTINCT (MAP Prod.fst funs) ∧ EVERY (fun (_, _, e) => check_exp_constructors env.c e) funs then
      (st, .Rval ⟨build_rec_env funs env nsEmpty, nsEmpty⟩)
    else (st, .Rerr (.Rabort .Rtype_error))
  | .Dtype _ tds =>
    if EVERY check_dup_ctors tds then
      ({st with next_type_stamp := st.next_type_stamp + tds.length},
       .Rval ⟨nsEmpty, build_tdefs st.next_type_stamp tds⟩)
    else (st, .Rerr (.Rabort .Rtype_error))
  | .Denv n =>
    match declare_env st.eval_state env with
    | none => (st, .Rerr (.Rabort .Rtype_error))
    | some (x, es') => ({st with eval_state := es'}, .Rval ⟨nsSing n x, nsEmpty⟩)
  | .Dtabbrev _ _ _ _ => (st, .Rval ⟨nsEmpty, nsEmpty⟩)
  | .Dexn _ cn ts =>
    ({st with next_exn_stamp := st.next_exn_stamp + 1},
     .Rval ⟨nsEmpty, nsSing cn (ts.length, ExnStamp st.next_exn_stamp)⟩)
  | .Dopen _ path =>
    match open_dec_env path env with
    | none => (st, .Rerr (.Rabort .Rtype_error))
    | some opened => (st, .Rval opened)
  | .Dmod mn ds =>
    match run_eval_decs env st ds with
    | (st', .Rval env') => (st', .Rval (smallStep.lift_dec_env mn env'))
    | (st', .Rerr err) => (st', .Rerr err)
  | .Dlocal lds ds =>
    match run_eval_decs env st lds with
    | (st', .Rval env') => run_eval_decs (extend_dec_env env' env) st' ds
    | (st', .Rerr err) => (st', .Rerr err)
termination_by d => sizeOf d

/- HOL4:   (run_eval_decs env st [] = (st,  Rval <| v := nsEmpty; c := nsEmpty |>)) ∧
  (run_eval_decs env st (d::ds) =
   case run_eval_dec env st d of
     (st', Rval env') =>
       (case run_eval_decs (extend_dec_env env' env) st' ds of
          (st'', r) =>
            (st'', combine_dec_result env' r))
   | (st',Rerr err) => (st',Rerr err)) -/
def run_eval_decs (env : sem_env v) (st : state φ) : List dec → state φ × result (sem_env v) v
  | [] => (st, .Rval ⟨nsEmpty, nsEmpty⟩)
  | d :: ds =>
    match run_eval_dec env st d with
    | (st', .Rval env') =>
      let (st'', r) := run_eval_decs (extend_dec_env env' env) st' ds
      (st'', combine_dec_result env' r)
    | (st', .Rerr err) => (st', .Rerr err)
termination_by ds => sizeOf ds

end
/- HOL4: ?run_eval run_eval_list run_eval_match.
    (!env e ^st.
       evaluate T env st e (run_eval env e st)) ∧
    (!env es ^st.
       evaluate_list T env st es (run_eval_list env es st)) ∧
    (!env v pes err_v ^st.
       evaluate_match T env st v pes err_v (run_eval_match env v pes err_v st)) -/
theorem run_eval_spec_lem {φ : Type} :
    ∃ (run_eval : sem_env v → exp → M v φ),
    ∃ (run_eval_list : sem_env v → List exp → M (List v) φ),
    ∃ (run_eval_match : sem_env v → v → List (pat × exp) → v → M v φ),
        (∀ env e (st : state φ),
           evaluate True env st e (run_eval env e st)) ∧
        (∀ env es (st : state φ),
           evaluate_list True env st es (run_eval_list env es st)) ∧
        (∀ env v pes err_v (st : state φ),
           evaluate_match True env st v pes err_v (run_eval_match env v pes err_v st)) := by 
  refine ⟨run_eval,run_eval_list,run_eval_match,?_,?_,?_⟩
  · intro env e st
    obtain ⟨s,r,h⟩ := bigClock.big_clocked_total st env e
    exact Classical.epsilon_spec (p := evaluate True env st e) ⟨(s,r),h⟩
  · intro env es st
    exact Classical.epsilon_spec (bigClock.big_clocked_list_total es env st)
  · intro env v pes err st
    obtain ⟨s,r,h⟩ := bigClock.eval_match_total (ast.Lit (ast.IntLit 0)) st env pes () st.clock v err
      ⟨fun k e _ s env => bigClock.big_clocked_total {s with clock := k} env e, Nat.le_refl _⟩
    exact Classical.epsilon_spec (p := evaluate_match True env st v pes err) ⟨(s,r),h⟩

/- HOL4: (∀env e st. evaluate T env st e (run_eval env e st)) ∧
  (∀env es st. evaluate_list T env st es (run_eval_list env es st)) ∧
  ∀env v pes err_v st. evaluate_match T env st v pes err_v (run_eval_match env v pes err_v st) -/
theorem run_eval_spec {φ : Type} :
    (∀ env e (st : state φ), evaluate True env st e (run_eval env e st)) ∧
      (∀ env es (st : state φ), evaluate_list True env st es (run_eval_list env es st)) ∧
      ∀ env v pes err_v (st : state φ), evaluate_match True env st v pes err_v (run_eval_match env v pes err_v st) := by 
  obtain ⟨f,g,h,hf,hg,hh⟩ := run_eval_spec_lem (φ := φ)
  exact ⟨fun env e st => Classical.epsilon_spec ⟨_,hf env e st⟩,
    fun env es st => Classical.epsilon_spec ⟨_,hg env es st⟩,
    fun env v ps err st => Classical.epsilon_spec ⟨_,hh env v ps err st⟩⟩

/- HOL4: !env e r st.
    evaluate T env st e r
    =
    (run_eval env e st = r) -/
theorem evaluate_run_eval {φ : Type} :
    ∀ env e r (st : state φ),
        evaluate True env st e r
        =
        (run_eval env e st = r) := by 
  intro env e r st
  have hs := run_eval_spec.1 env e st
  apply propext
  constructor
  · intro h; exact determ.big_exp_determ.1 _ _ _ _ _ hs _ h
  · rintro rfl; exact hs

/- HOL4: !env es r st.
    evaluate_list T env st es r
    =
    (run_eval_list env es st = r) -/
theorem evaluate_run_eval_list {φ : Type} :
    ∀ env es r (st : state φ),
        evaluate_list True env st es r
        =
        (run_eval_list env es st = r) := by 
  intro env es r st
  have hs := run_eval_spec.2.1 env es st
  apply propext
  constructor
  · intro h; exact determ.big_exp_determ.2.1 _ _ _ _ _ hs _ h
  · rintro rfl; exact hs

/- HOL4: !env v pes r err_v st.
    evaluate_match T env st v pes err_v r
    =
    (run_eval_match env v pes err_v st = r) -/
theorem evaluate_run_eval_match {φ : Type} :
    ∀ env v pes r err_v (st : state φ),
        evaluate_match True env st v pes err_v r
        =
        (run_eval_match env v pes err_v st = r) := by 
  intro env v ps r err st
  have hs := run_eval_spec.2.2 env v ps err st
  apply propext
  constructor
  · intro h; exact determ.big_exp_determ.2.2 _ _ _ _ _ _ _ hs _ h
  · rintro rfl; exact hs

/- HOL4: ((\ (x,y). f x y) z) = f (FST z) (SND z) -/
theorem remove_lambda_pair {α β γ : Type} (f : α → β → γ) (z : α × β) :
    (fun (x, y) => f x y) z = f z.1 z.2 := by cases z; rfl

/- HOL4: FST = (\ (x,y, z).x) -/
theorem fst_lem {α β γ : Type} : @Prod.fst α (β × γ) = (fun (x, _, _) => x) := by rfl

/- HOL4: (!^st env l.
    run_eval env (Lit l)
    =
    return (Litv l)) ∧
  (!^st env e.
    run_eval env (Raise e)
    =
    do v1 <- run_eval env e;
       raise (Rraise v1)
    od) ∧
  (!env e1 pes.
     run_eval env (Handle e1 pes)
     =
     (\st.
        case run_eval env e1 ^st of
          (st', Rerr (Rraise v)) =>
            (if can_pmatch_all env.c st'.refs (MAP FST pes) v then
               run_eval_match env v pes v st'
             else raise (Rabort Rtype_error) st')
        | (st', r) => (st',r))) ∧
  (!env cn es.
     run_eval env (Con cn es)
     =
     case cn of
       NONE =>
         do vs <- run_eval_list env (REVERSE es);
            return (Conv NONE (REVERSE vs))
         od
     | SOME n =>
         (case nsLookup env.c n of
          | NONE => raise (Rabort Rtype_error)
          | SOME (l,t) =>
              if l = LENGTH es then
                do vs <- run_eval_list env (REVERSE es);
                   return (Conv (SOME t) (REVERSE vs))
                od
              else
                raise (Rabort Rtype_error))) ∧
  (!env n.
     run_eval env (Var n)
     =
     case nsLookup env.v n of
       NONE => raise (Rabort Rtype_error)
     | SOME v => return v) ∧
  (!env n e.
     run_eval env (Fun n e)
     =
     return (Closure env n e)) ∧
  (!env op e1 e2.
     run_eval env (App op es)
     =
     do
       vs <- run_eval_list env (REVERSE es);
       ^st <- get_store;
       (if op = Opapp then
            (case do_opapp (REVERSE vs) of
             | NONE => raise (Rabort Rtype_error)
             | SOME (env', e3) =>
                 do () <- dec_clock;
                    run_eval env' e3
                 od)
        else if op = ThunkOp ForceThunk then
            (case dest_thunk (REVERSE vs) st.refs of
             | BadRef => raise (Rabort Rtype_error)
             | NotThunk => raise (Rabort Rtype_error)
             | IsThunk Evaluated v => return v
             | IsThunk NotEvaluated f =>
                case do_opapp [f; Conv NONE []] of
                | SOME (env',e) => do
                    () <- dec_clock;
                    v2 <- run_eval env' e;
                    ^st <- get_store;
                    (case update_thunk (REVERSE vs) st.refs [v2] of
                     | NONE => raise (Rabort Rtype_error)
                     | SOME refs => do
                        () <- set_store (st with refs := refs);
                        return v2;
                     od)
                  od
                | NONE => raise (Rabort Rtype_error))
        else if op = Eval then
            raise (Rabort Rtype_error)
        else if op = PtrEq then
            (case REVERSE vs of
               [v1; v2] =>
                 (case do_eq v1 v2 of
                    Eq_type_error => raise (Rabort Rtype_error)
                  | Eq_val b =>
                      do () <- set_store (st with ptr_eq_oracle :=
                                 (0 =+ shift_seq 1 (st.ptr_eq_oracle 0)) st.ptr_eq_oracle);
                         return (Boolv (b ∧ st.ptr_eq_oracle 0 0))
                      od)
             | _ => raise (Rabort Rtype_error))
        else
            (case do_app (st.refs,st.ffi) op (REVERSE vs) of
             | NONE => raise (Rabort Rtype_error)
             | SOME ((refs',ffi'),res) =>
              do () <- set_store (st with <| refs := refs'; ffi := ffi' |>);
                 combin$C return res
              od))
     od) ∧
  (!env lop e1 e2.
     run_eval env (Log lop e1 e2)
     =
     do v1 <- run_eval env e1;
        case do_log lop v1 e2 of
          NONE => raise (Rabort Rtype_error)
        | SOME (Val v) => return v
        | SOME (Exp e') => run_eval env e'
     od) ∧
  (!env e1 e2 e3.
     run_eval env (If e1 e2 e3)
     =
     do v1 <- run_eval env e1;
        case do_if v1 e2 e3 of
          NONE => raise (Rabort Rtype_error)
        | SOME e' => run_eval env e'
     od) ∧
  (!env e pes.
     run_eval env (Mat e pes)
     =
     do v <- run_eval env e;
        ^st <- get_store;
        (if can_pmatch_all env.c st.refs (MAP FST pes) v then
           run_eval_match env v pes bind_exn_v
         else result_raise (Rabort Rtype_error))
     od) ∧
  (!env x e1 e2.
     run_eval env (Let x e1 e2)
     =
     do v1 <- run_eval env e1;
        run_eval (env with v := nsOptBind x v1 env.v) e2
     od) ∧
  (!env funs e.
     run_eval env (Letrec funs e)
     =
     if ALL_DISTINCT (MAP FST funs) then
       run_eval (env with v := build_rec_env funs env env.v) e
     else
       raise (Rabort Rtype_error)) ∧
  (!env t e.
     run_eval env (Tannot e t)
     =
     run_eval env e) ∧
  (!env l e.
     run_eval env (Lannot e l)
     =
     run_eval env e) ∧
  (!env path e.
     run_eval env (Open path e)
     =
     case open_dec_env path env of
       NONE => raise (Rabort Rtype_error)
     | SOME opened => run_eval (extend_dec_env opened env) e) ∧
  (!env e sa.
     run_eval env (Assert e sa)
     =
     do v <- run_eval env e;
        if check_shape env.c sa v then return v
        else raise (Rabort Rtype_error)
     od) ∧
  (!env.
     run_eval_list env []
     =
     return []) ∧
  (!env e es.
     run_eval_list env (e::es)
     =
     do v <- run_eval env e;
        vs <- run_eval_list env es;
        return (v::vs)
     od) ∧
  (!env v err_v.
     run_eval_match env v [] err_v
     =
     raise (Rraise err_v)) ∧
  (!env v p e pes err_v.
     run_eval_match env v ((p,e)::pes) err_v
     =
     do ^st <- get_store;
        if ALL_DISTINCT (pat_bindings p) then
          case pmatch env.c st.refs p v [] of
            Match_type_error => raise (Rabort Rtype_error)
          | No_match => run_eval_match env v pes err_v
          | Match env' => run_eval (env with v := nsAppend (alist_to_ns env') env.v) e
        else
          raise (Rabort Rtype_error)
     od) -/
theorem run_eval_def {φ φ1 φ2 φ4 φ5 φ6 φ8 φ9 φ11 φ12 φ13 φ14 φ15 φ16 φ17 φ18 φ19 α β : Type}
    (es : List exp) :
    (∀ (st : state φ) env l, @run_eval φ1 env (Lit l) = result_return (Litv l)) ∧
    (∀ (st : state φ) env e, @run_eval φ2 env (Raise e) =
      result_bind (run_eval env e) (fun v1 => result_raise (Rraise v1))) ∧
    (∀ env e1 pes, @run_eval φ env (Handle e1 pes) = fun st =>
      match run_eval env e1 st with
      | (st', .Rerr (.Rraise v)) =>
        if can_pmatch_all env.c st'.refs (MAP Prod.fst pes) v then run_eval_match env v pes v st'
        else result_raise (Rabort Rtype_error) st'
      | (st', r) => (st', r)) ∧
    (∀ env cn es, @run_eval φ4 env (Con cn es) =
      match cn with
      | none => result_bind (run_eval_list env (REVERSE es))
          (fun vs => result_return (Conv none (REVERSE vs)))
      | some n =>
        match nsLookup env.c n with
        | none => result_raise (Rabort Rtype_error)
        | some (l,t) =>
          if l = LENGTH es then result_bind (run_eval_list env (REVERSE es))
            (fun vs => result_return (Conv (some t) (REVERSE vs)))
          else result_raise (Rabort Rtype_error)) ∧
    (∀ env n, @run_eval φ5 env (Var n) =
      match nsLookup env.v n with
      | none => result_raise (Rabort Rtype_error)
      | some v => result_return v) ∧
    (∀ env n e, @run_eval φ6 env (Fun n e) = result_return (Closure env n e)) ∧
    (∀ env op (e1 : α) (e2 : β), @run_eval φ env (App op es) =
      result_bind (run_eval_list env (REVERSE es)) (fun vs => result_bind get_store (fun st =>
        if op = Opapp then
          match do_opapp (REVERSE vs) with
          | none => result_raise (Rabort Rtype_error)
          | some (env',e3) => result_bind dec_clock (fun () => run_eval env' e3)
        else if op = ThunkOp ForceThunk then
          match dest_thunk (REVERSE vs) st.refs with
          | .BadRef => result_raise (Rabort Rtype_error)
          | .NotThunk => result_raise (Rabort Rtype_error)
          | .IsThunk .Evaluated v => result_return v
          | .IsThunk .NotEvaluated f =>
            match do_opapp [f, Conv none []] with
            | none => result_raise (Rabort Rtype_error)
            | some (env',e) => result_bind dec_clock (fun () => result_bind (run_eval env' e)
                (fun v2 => result_bind get_store (fun st =>
                  match update_thunk (REVERSE vs) st.refs [v2] with
                  | none => result_raise (Rabort Rtype_error)
                  | some refs => result_bind (set_store { st with refs := refs })
                      (fun () => result_return v2))))
        else if op = Eval then result_raise (Rabort Rtype_error)
        else if op = PtrEq then
          match REVERSE vs with
          | [v1, v2] =>
            match do_eq v1 v2 with
            | .Eq_type_error => result_raise (Rabort Rtype_error)
            | .Eq_val b => result_bind (set_store { st with ptr_eq_oracle := UPDATE 0 (misc.shift_seq 1 (st.ptr_eq_oracle 0)) st.ptr_eq_oracle })
                (fun () => result_return (Boolv (b ∧ st.ptr_eq_oracle 0 0)))
          | _ => result_raise (Rabort Rtype_error)
        else
          match do_app (st.refs, st.ffi) op (REVERSE vs) with
          | none => result_raise (Rabort Rtype_error)
          | some ((refs',ffi'),res) => result_bind (set_store { st with refs := refs', ffi := ffi' })
              (fun () => HOL.C state_transformer.UNIT res)))) ∧
    (∀ env lop e1 e2, @run_eval φ8 env (Log lop e1 e2) =
      result_bind (run_eval env e1) (fun v1 =>
        match do_log lop v1 e2 with
        | none => result_raise (Rabort Rtype_error)
        | some (.Val v) => result_return v
        | some (.Exp e') => run_eval env e')) ∧
    (∀ env e1 e2 e3, @run_eval φ9 env (If e1 e2 e3) =
      result_bind (run_eval env e1) (fun v1 =>
        match do_if v1 e2 e3 with
        | none => result_raise (Rabort Rtype_error)
        | some e' => run_eval env e')) ∧
    (∀ env e pes, @run_eval φ env (Mat e pes) =
      result_bind (run_eval env e) (fun v => result_bind get_store (fun st =>
        if can_pmatch_all env.c st.refs (MAP Prod.fst pes) v then run_eval_match env v pes bind_exn_v
        else result_raise (Rabort Rtype_error)))) ∧
    (∀ env x e1 e2, @run_eval φ11 env (Let x e1 e2) =
      result_bind (run_eval env e1) (fun v1 => run_eval { env with v := nsOptBind x v1 env.v } e2)) ∧
    (∀ env funs e, @run_eval φ12 env (Letrec funs e) =
      if ALL_DISTINCT (MAP Prod.fst funs) then run_eval { env with v := build_rec_env funs env env.v } e
      else result_raise (Rabort Rtype_error)) ∧
    (∀ env t e, @run_eval φ13 env (Tannot e t) = run_eval env e) ∧
    (∀ env l e, @run_eval φ14 env (Lannot e l) = run_eval env e) ∧
    (∀ env path e, @run_eval φ15 env (Open path e) =
      match open_dec_env path env with
      | none => result_raise (Rabort Rtype_error)
      | some opened => run_eval (extend_dec_env opened env) e) ∧
    (∀ env e sa, @run_eval φ16 env (Assert e sa) =
      result_bind (run_eval env e) (fun v => if check_shape env.c sa v then result_return v
        else result_raise (Rabort Rtype_error))) ∧
    (∀ env, @run_eval_list φ17 env [] = result_return []) ∧
    (∀ env e es, @run_eval_list φ18 env (e :: es) = result_bind (run_eval env e)
      (fun v => result_bind (run_eval_list env es) (fun vs => result_return (v :: vs)))) ∧
    (∀ env v err_v, @run_eval_match φ19 env v [] err_v = result_raise (Rraise err_v)) ∧
    (∀ env v p e pes err_v, @run_eval_match φ env v ((p,e) :: pes) err_v =
      result_bind get_store (fun st =>
        if ALL_DISTINCT (pat_bindings p) then
          match pmatch env.c st.refs p v [] with
          | .Match_type_error => result_raise (Rabort Rtype_error)
          | .No_match => run_eval_match env v pes err_v
          | .Match env' => run_eval { env with v := nsAppend (alist_to_ns env') env.v } e
        else result_raise (Rabort Rtype_error))) := by 
  repeat' apply And.intro
  all_goals intros; funext st
  all_goals
    first
    | (change run_eval _ _ _ = _
       generalize he : run_eval _ _ _ = res
       have h := Eq.mpr (evaluate_run_eval _ _ _ _) he
       cases h)
    | (change run_eval_list _ _ _ = _
       generalize he : run_eval_list _ _ _ = res
       have h := Eq.mpr (evaluate_run_eval_list _ _ _ _) he
       cases h)
    | (change run_eval_match _ _ _ _ _ = _
       generalize he : run_eval_match _ _ _ _ _ = res
       have h := Eq.mpr (evaluate_run_eval_match _ _ _ _ _ _) he
       cases h)
  all_goals try simp_all [evaluate_run_eval,evaluate_run_eval_list,evaluate_run_eval_match,
    result_bind,result_raise,result_return,get_store,set_store,dec_clock,HOL.C,state_transformer.UNIT]
  all_goals
    repeat' (split <;> rename_i h <;> try subst_vars)
    all_goals try simp_all [do_con_check,build_conv,result_bind,result_return,result_raise,LENGTH,REVERSE,eq_comm]
    all_goals first
      | (generalize hl : nsLookup _ _ = opt at *
         cases opt with
         | none => simp_all [result_raise]
         | some p =>
           obtain ⟨len,stamp⟩ := p
           simp_all [result_bind,result_return,result_raise,eq_comm])
      | (generalize hl : List.reverse _ = vs
         have hlen := congrArg List.length hl
         cases vs with
         | nil => rfl
         | cons a tl =>
           cases tl with
           | nil => rfl
           | cons b tl =>
             cases tl with
             | nil => simp_all [LENGTH]
             | cons => rfl)

/- HOL4: (!env (st:'a state) d st' r.
     (run_eval_dec env st d = (st', r)) ⇒
     evaluate_dec T env st d (st', r)) ∧
  (!env (st:'a state) ds st'  r.
     (run_eval_decs env st ds = (st',r)) ⇒
     evaluate_decs T env st ds (st',r)) -/
theorem run_eval_decs_spec {φ : Type} :
    (∀ env (st : state φ) d st' r,
         (run_eval_dec env st d = (st', r)) →
         evaluate_dec True env st d (st', r)) ∧
      (∀ env (st : state φ) ds st'  r,
         (run_eval_decs env st ds = (st',r)) →
         evaluate_decs True env st ds (st',r)) := by 
  constructor
  · intro env st d st' r he
    obtain ⟨res,hr⟩ := bigClock.big_clocked_dec_total env st d
    have eqn : run_eval_dec env st d = res := by
      apply evaluate_dec.rec
        (motive_1 := fun env st d r _ => run_eval_dec env st d = r)
        (motive_2 := fun env st ds r _ => run_eval_decs env st ds = r) (t := hr) <;>
      intros <;> first
      | (rw [run_eval_dec] <;> simp_all [evaluate_run_eval, smallStep.lift_dec_env])
      | (rw [run_eval_decs] <;> simp_all [evaluate_run_eval])
    rw [← eqn,he] at hr
    exact hr
  · intro env st ds st' r he
    obtain ⟨res,hr⟩ := bigClock.big_clocked_decs_total ds env st
    have eqn : run_eval_decs env st ds = res := by
      apply evaluate_decs.rec
        (motive_1 := fun env st d r _ => run_eval_dec env st d = r)
        (motive_2 := fun env st ds r _ => run_eval_decs env st ds = r) (t := hr) <;>
      intros <;> first
      | (rw [run_eval_dec] <;> simp_all [evaluate_run_eval, smallStep.lift_dec_env])
      | (rw [run_eval_decs] <;> simp_all [evaluate_run_eval])
    rw [← eqn,he] at hr
    exact hr

/- HOL4: ∀env d r st. evaluate_dec T env st d r ⇔ run_eval_dec env st d = r -/
theorem evaluate_dec_run_eval_dec {φ : Type} :
    ∀ env d r (st : state φ), evaluate_dec True env st d r ↔ run_eval_dec env st d = r := by 
  intro env d r st
  obtain ⟨s',rv,hr⟩ : ∃ s' rv, run_eval_dec env st d = (s',rv) := ⟨_,_,rfl⟩
  have hs := run_eval_decs_spec.1 env st d _ _ hr
  rw [← hr] at hs
  constructor
  · intro h; exact determ.decs_determ.1 _ _ _ _ _ hs _ h
  · rintro rfl; exact hs

/- HOL4: ∀env ds r st. evaluate_decs T env st ds r ⇔ run_eval_decs env st ds = r -/
theorem evaluate_decs_run_eval_decs {φ : Type} :
    ∀ env ds r (st : state φ), evaluate_decs True env st ds r ↔ run_eval_decs env st ds = r := by 
  intro env ds r st
  obtain ⟨s',rv,hr⟩ : ∃ s' rv, run_eval_decs env st ds = (s',rv) := ⟨_,_,rfl⟩
  have hs := run_eval_decs_spec.2 env st ds _ _ hr
  rw [← hr] at hs
  constructor
  · intro h; exact determ.decs_determ.2 _ _ _ _ _ hs _ h
  · rintro rfl; exact hs

end interp
