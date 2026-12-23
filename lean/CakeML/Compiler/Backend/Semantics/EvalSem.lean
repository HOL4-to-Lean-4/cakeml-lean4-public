import CakeML.Prelude.TypeDefinition
import CakeML.Prelude.SemanticsSizes
import CakeML.Semantics.Ast
import CakeML.Semantics.Namespace
import CakeML.Semantics.Ffi.Ffi
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.Evaluate
import CakeML.Prelude.LogicalOverloads
noncomputable section
open Classical
namespace evalSem
open HOL misc ast «namespace» ffi fpSem mlstring

open semanticPrimitives hiding state declare_env do_eval do_eval_init reset_env_generation
open evaluate (list_result)
set_option maxHeartbeats 2400000
/- HOL4: Type compiler_args = ``: ((num # num) # v # dec list)`` -/
abbrev compiler_args := (Nat × Nat) × v × List dec
/- HOL4: Type compiler_fun = ``: compiler_args ->
     (v # mlstring # word64 list)option`` -/
abbrev compiler_fun := compiler_args → Option (v × mlstring × List word64)
/- HOL4: Datatype:
 eval_decs_state =
  <|
    compiler : compiler_fun ;
    (* state must be encoded as v somehow *)
    compiler_state : v ;
    env_id_counter : (num # num # num) ;
    (* decs must also be encoded as v *)
    decode_decs : v ->  ( dec list)option ;
    (* the compiler closure given at initialisation (EvalRun mode) *)
    closure : v
  |>
End -/
structure eval_decs_state where
  compiler : compiler_fun
  compiler_state : v
  env_id_counter : Nat × Nat × Nat
  decode_decs : v → Option (List dec)
  closure : v
  deriving Nonempty
/- HOL4: Definition add_decs_generation_def:
  add_decs_generation (s:eval_decs_state) =
    match s.env_id_counter with
      (cur_gen,next_id,next_gen) =>
        s with env_id_counter := (next_gen,0,next_gen + 1)
End -/
def add_decs_generation (s : eval_decs_state) :=
  let g := s.env_id_counter.2.2
  {s with env_id_counter := (g,0,g+1)}
/- HOL4: Definition concrete_v_def:
  (concrete_v v ⇔
     match v with
     | Loc _ _ => T
     | Litv _ => T
     | Conv v_ vs => concrete_v_list vs
     | Vectorv vs => concrete_v_list vs
     | _ => F) ∧
  (concrete_v_list [] ⇔ T) ∧
  (concrete_v_list (v::vs) ⇔ concrete_v v ∧ concrete_v_list vs) -/
mutual
def concrete_v : v → Prop
  | Loc _ _ | Litv _ => True
  | Conv _ xs | Vectorv xs => concrete_v_list xs
  | _ => False
def concrete_v_list : List v → Prop
  | [] => True
  | x::xs => concrete_v x ∧ concrete_v_list xs
end
/- HOL4: Definition compiler_agrees_def:
  compiler_agrees (f:((num#num)#v#(dec)list ->(v#mlstring#(word64)list)option))
      args (st_v,bs_v,ws_v) ⇔
    match (f args,args,v_to_mlstring bs_v,v_to_word64_list ws_v) with
    | (SOME (st,c_bs,c_ws),(v16,prev_st_v,_),SOME bs,SOME ws) =>
        st = st_v ∧ c_bs = bs ∧ c_ws = ws ∧ concrete_v st_v ∧
        concrete_v prev_st_v
    | _ => F
End -/
def compiler_agrees (f : compiler_fun) (a : compiler_args) (r : v × v × v) : Prop :=
  match f a, v_to_mlstring r.2.1, v_to_word64_list r.2.2 with
  | some (st,c_bs,c_ws), some bs, some ws =>
      st = r.1 ∧ c_bs = bs ∧ c_ws = ws ∧ concrete_v r.1 ∧ concrete_v a.2.1
  | _, _, _ => False
/- HOL4: Inductive compiler_reach:
[~refl:]
  compiler_reach (compiler:compiler_fun) st0 st0
[~step:]
  compiler_reach compiler st0 st1 ∧
  compiler (id,st1,decs) = SOME (st2,bs,ws) ⇒
  compiler_reach compiler st0 st2
End -/
inductive compiler_reach (f : compiler_fun) (st0 : v) : v → Prop where
  | refl : compiler_reach f st0 st0
  | step {st1 st2 i ds bs ws} : compiler_reach f st0 st1 →
      f (i,st1,ds) = some (st2,bs,ws) → compiler_reach f st0 st2
/- HOL4: Definition compiler_closure_def:
  compiler_closure (compiler:compiler_fun) decode st0 cl (:'ffi) ⇔
    ∀gen id st_v decs_v decs.
      compiler_reach compiler st0 st_v ∧
      data_v st_v ∧ data_v decs_v ∧ decode decs_v = SOME decs ⇒
      ∃env exp.
        do_opapp [cl; Conv NONE [Conv NONE [nat_to_v gen; nat_to_v id];
                                 st_v; decs_v]] = SOME (env,exp) ∧
        ∀refs po.
          ∃ck refs' po' r.
            (∀(s:'ffi semanticPrimitives$state).
               s.eval_state = NONE ∧ s.refs = refs ∧ s.ptr_eq_oracle = po ⇒
               evaluate$evaluate (s with clock := ck) env [exp] =
                 (s with <| clock := 0; refs := refs ++ refs';
                            ptr_eq_oracle := po' |>, r)) ∧
            match compiler ((gen,id),st_v,decs) with
            | NONE => r = Rerr (Rraise bind_exn_v)
            | SOME (st_v2,bs,ws) =>
                ∃bs_v ws_v.
                  r = Rval [Conv NONE [st_v2; bs_v; ws_v]] ∧
                  v_to_mlstring bs_v = SOME bs ∧
                  v_to_word64_list ws_v = SOME ws
End -/
def compiler_closure {φ : Type} (f : compiler_fun) (decode : v → Option (List dec))
    (st0 cl : v) (_ : itself φ) : Prop :=
  ∀ gen i st dv ds, compiler_reach f st0 st ∧ data_v st ∧ data_v dv ∧ decode dv = some ds →
    ∃ env e, do_opapp [cl, Conv none [Conv none [nat_to_v gen, nat_to_v i],st,dv]] = some (env,e) ∧
      ∀ refs po, ∃ ck refs' po' r,
        (∀ s : semanticPrimitives.state φ, s.eval_state = none ∧ s.refs = refs ∧ s.ptr_eq_oracle = po →
          evaluate.evaluate {s with clock := ck} env [e] =
            ({s with clock := 0, refs := refs ++ refs', ptr_eq_oracle := po'},r)) ∧
        match f ((gen,i),st,ds) with
        | none => r = Rerr (Rraise bind_exn_v)
        | some (st2,bs,ws) => ∃ b w, r = Rval [Conv none [st2,b,w]] ∧
            v_to_mlstring b = some bs ∧ v_to_word64_list w = some ws
/- HOL4: Definition closure_ptr_eq_def:
  closure_ptr_eq cl arg refs po (:'ffi) =
    @po'. ∃env exp ck refs' r.
      do_opapp [cl; arg] = SOME (env,exp) ∧
      r ≠ Rerr (Rabort Rtimeout_error) ∧
      ∀(s:'ffi semanticPrimitives$state).
        s.eval_state = NONE ∧ s.refs = refs ∧ s.ptr_eq_oracle = po ⇒
        evaluate$evaluate (s with clock := ck) env [exp] =
          (s with <| clock := 0; refs := refs ++ refs';
                     ptr_eq_oracle := po' |>, r)
End -/
def closure_ptr_eq {φ : Type} (cl arg : v) (refs : store v) (po : Nat → Nat → Prop)
    (_ : itself φ) : Nat → Nat → Prop :=
  SELECT fun po' => ∃ env e ck refs' r, do_opapp [cl,arg] = some (env,e) ∧
    r ≠ Rerr (Rabort Rtimeout_error) ∧
    ∀ s : semanticPrimitives.state φ, s.eval_state = none ∧ s.refs = refs ∧ s.ptr_eq_oracle = po →
      evaluate.evaluate {s with clock := ck} env [e] =
        ({s with clock := 0, refs := refs ++ refs', ptr_eq_oracle := po'},r)
/- HOL4: Type eval_oracle_fun = “:num -> compiler_args” -/
abbrev eval_oracle_fun := Nat → compiler_args
/- HOL4: Datatype:
  eval_oracle_state =
  <|
    oracle : eval_oracle_fun ;
    custom_do_eval : v list -> eval_oracle_fun ->
         ((num # num) # eval_oracle_fun # dec list) option ;
    envs : ((v sem_env) list) list ;
    generation : num
  |>
End -/
structure eval_oracle_state where
  oracle : eval_oracle_fun
  custom_do_eval : List v → eval_oracle_fun → Option ((Nat × Nat) × eval_oracle_fun × List dec)
  envs : List (List (sem_env v))
  generation : Nat
  deriving Nonempty
/- HOL4: Datatype:
  eval_state =
     EvalDecs eval_decs_state
   | EvalOracle eval_oracle_state
   | EvalRun eval_decs_state
   | EvalPending eval_decs_state
End -/
inductive eval_state where
  | EvalDecs : eval_decs_state → eval_state
  | EvalOracle : eval_oracle_state → eval_state
  | EvalRun : eval_decs_state → eval_state
  | EvalPending : eval_decs_state → eval_state
  deriving Nonempty
export eval_state (EvalDecs EvalOracle EvalRun EvalPending)
/- HOL4: Datatype:
  state =
  <| clock : num
   ; refs  : v store
   ; ffi : 'ffi ffi_state
   ; next_type_stamp : num
   ; next_exn_stamp : num
   ; eval_state : eval_state option
   (* oracle deciding whether each successive PtrEq returns the result of
      structural equality (T) or is attenuated to false (F); indexed first by
      install epoch, which advances at every Eval, and then by position
      within that epoch *)
   ; ptr_eq_oracle : num -> num -> bool
   |>
End -/
structure state (φ : Type) where
  clock : Nat
  refs : store v
  ffi : ffi_state φ
  next_type_stamp : Nat
  next_exn_stamp : Nat
  eval_state : Option evalSem.eval_state
  ptr_eq_oracle : Nat → Nat → Prop

/- HOL4: evalSem$state is inhabited for each HOL foreign state type. -/
instance {φ : Type} [h : Nonempty φ] : Nonempty (state φ) := by
  obtain ⟨x⟩ := h
  exact ⟨{ clock := 0, refs := [], next_type_stamp := 0, next_exn_stamp := 0,
           ffi := initial_ffi_state (fun _ _ _ _ => .Oracle_final .FFI_failed) x,
           eval_state := none, ptr_eq_oracle := K (K False) }⟩

/- HOL4: Definition lookup_env_def:
  lookup_env s (i,j) =
    case oEL i s.envs of NONE => NONE | SOME gen_envs => oEL j gen_envs
End -/
def lookup_env (s : eval_oracle_state) (p : Nat × Nat) :=
  match oEL p.1 s.envs with
  | none => none
  | some gen_envs => oEL p.2 gen_envs
/- HOL4: Definition add_env_generation_def:
  add_env_generation s =
    s with <|generation := LENGTH s.envs; envs := s.envs ⧺ [[]]|>
End -/
def add_env_generation (s : eval_oracle_state) :=
  {s with generation := s.envs.length, envs := s.envs ++ [[]]}
/- HOL4: Definition declare_env_def:
  declare_env (es : eval_state option) env =
    match es with
    | NONE => NONE
    | SOME (EvalDecs s) =>
      (match s.env_id_counter with
         (cur_gen,next_id,next_gen) =>
           SOME
             (Env env (cur_gen,next_id),
              SOME
                (EvalDecs
                   (s with
                    env_id_counter := (cur_gen,next_id + 1,next_gen)))))
    | SOME (EvalRun s) =>
      (match s.env_id_counter with
         (cur_gen,next_id,next_gen) =>
           SOME
             (Env env (cur_gen,next_id),
              SOME
                (EvalRun
                   (s with
                    env_id_counter := (cur_gen,next_id + 1,next_gen)))))
    | SOME (EvalPending s) =>
      (match s.env_id_counter with
         (cur_gen,next_id,next_gen) =>
           SOME
             (Env env (cur_gen,next_id),
              SOME
                (EvalPending
                   (s with
                    env_id_counter := (cur_gen,next_id + 1,next_gen)))))
    | SOME (EvalOracle s') =>
      match oEL s'.generation s'.envs with
      | NONE => NONE
      | SOME gen_envs =>
        SOME
          (Conv NONE [nat_to_v s'.generation; nat_to_v (LENGTH gen_envs)],
           SOME
             (EvalOracle
                (s' with
                 envs := LUPDATE (gen_envs ⧺ [env]) s'.generation s'.envs)))
End -/
def declare_env (es : Option eval_state) (env : sem_env v) : Option (v × Option eval_state) :=
  let next (s : eval_decs_state) (k : eval_decs_state → eval_state) :=
    let (g,i,j) := s.env_id_counter
    some (Env env (g,i), some (k {s with env_id_counter := (g,i+1,j)}))
  match es with
  | none => none
  | some (EvalDecs s) => next s EvalDecs
  | some (EvalRun s) => next s EvalRun
  | some (EvalPending s) => next s EvalPending
  | some (EvalOracle s) =>
    match oEL s.generation s.envs with
    | none => none
    | some xs =>
      some (Conv none [nat_to_v s.generation,nat_to_v xs.length],
            some (EvalOracle {s with envs := LUPDATE (xs ++ [env]) s.generation s.envs}))
/- HOL4: Definition do_eval_def:
  do_eval vs (es : eval_state option) =
    match (es,vs) with
    | (SOME (EvalDecs s),[Env env id; st_v; decs_v; st_v2; bs_v; ws_v]) =>
      (match s.decode_decs decs_v with
         NONE => NONE
       | SOME decs =>
         if
           st_v = s.compiler_state ∧ concrete_v decs_v ∧
           compiler_agrees s.compiler (id,st_v,decs) (st_v2,bs_v,ws_v)
         then
           SOME
             (env,decs,
              SOME
                (EvalDecs
                   (add_decs_generation (s with compiler_state := st_v2))))
         else NONE)
    | (SOME (EvalOracle s'),vs) =>
      (match s'.custom_do_eval vs s'.oracle with
         NONE => NONE
       | SOME (env_id,oracle,decs) =>
           match lookup_env s' env_id with
             NONE => NONE
           | SOME env =>
               SOME
               (env,decs,
                SOME
                (EvalOracle (add_env_generation (s' with oracle := oracle)))))
    | _ => NONE
End -/
def do_eval (vs : List v) (es : Option eval_state) : Option (sem_env v × List dec × Option eval_state) :=
  match es,vs with
  | some (EvalDecs s), [Env env i, st, dv, st2, b, w] =>
    match s.decode_decs dv with
    | none => none
    | some ds =>
      if st = s.compiler_state ∧ concrete_v dv ∧ compiler_agrees s.compiler (i,st,ds) (st2,b,w)
      then some (env,ds,some (EvalDecs (add_decs_generation {s with compiler_state := st2})))
      else none
  | some (EvalOracle s), xs =>
    match s.custom_do_eval xs s.oracle with
    | none => none
    | some (i,o,ds) =>
      match lookup_env s i with
      | none => none
      | some env => some (env,ds,some (EvalOracle (add_env_generation {s with oracle := o})))
  | _,_ => none
/- HOL4: Definition do_eval_run_def:
  do_eval_run vs (s : eval_decs_state) =
    match vs with
    | [Env env id; decs_v] =>
      (match s.decode_decs decs_v with
         NONE => NONE
       | SOME decs =>
         if ¬(data_v decs_v ∧ data_v s.compiler_state) then NONE else
         match s.compiler (id,s.compiler_state,decs) with
           NONE => SOME (INL (Conv NONE [Env env id;
                                         Litv (StrLit «Compiler error»)]))
         | SOME (st_v2,_,_) =>
             if data_v st_v2 then
               SOME (INR (env,decs,
                          add_decs_generation (s with compiler_state := st_v2)))
             else NONE)
    | _ => NONE
End -/
def do_eval_run (vs : List v) (s : eval_decs_state) :
    Option (Sum v (sem_env v × List dec × eval_decs_state)) :=
  match vs with
  | [Env env i,dv] =>
    match s.decode_decs dv with
    | none => none
    | some ds =>
      if ¬(data_v dv ∧ data_v s.compiler_state) then none else
      match s.compiler (i,s.compiler_state,ds) with
      | none => some (.inl (Conv none [Env env i,Litv (StrLit (mlit "Compiler error"))]))
      | some (st,_,_) => if data_v st then
          some (.inr (env,ds,add_decs_generation {s with compiler_state := st})) else none
  | _ => none
/- HOL4: Definition do_eval_init_def:
  do_eval_init vs (es : eval_state option) (:'ffi) =
    match (es,vs) with
    | (SOME (EvalPending s),[Conv NONE [st_v; cl]]) =>
        if st_v = s.compiler_state ∧
           compiler_closure s.compiler s.decode_decs s.compiler_state cl (:'ffi)
        then SOME (EvalRun (s with closure := cl)) else NONE
    | _ => NONE
End -/
def do_eval_init {φ : Type} (vs : List v) (es : Option eval_state) (t : itself φ) : Option eval_state :=
  match es,vs with
  | some (EvalPending s), [Conv none [st,cl]] =>
    if st = s.compiler_state ∧ compiler_closure s.compiler s.decode_decs s.compiler_state cl t
    then some (EvalRun {s with closure := cl}) else none
  | _,_ => none
/- HOL4: Definition do_eval_fail_def:
  do_eval_fail vs (es : eval_state option) =
    match es with
    | SOME (EvalPending _) =>
        (match vs with
         | [env_v; _] => SOME (Conv NONE [env_v; Litv (StrLit «Compiler error»)])
         | _ => NONE)
    | SOME (EvalRun s) =>
        (match do_eval_run vs s with
         | SOME (INL v) => SOME v
         | _ => NONE)
    | _ => NONE
End -/
def do_eval_fail (vs : List v) (es : Option eval_state) : Option v :=
  match es with
  | some (EvalPending _) =>
    match vs with
    | [x,_] => some (Conv none [x,Litv (StrLit (mlit "Compiler error"))])
    | _ => none
  | some (EvalRun s) =>
    match do_eval_run vs s with
    | some (.inl x) => some x
    | _ => none
  | _ => none
/- HOL4: Definition eval_fail_ptr_eq_def:
  eval_fail_ptr_eq vs (es : eval_state option) refs po (:'ffi) =
    match (es,vs) with
    | (SOME (EvalRun s),[Env env (gen,id); decs_v]) =>
        closure_ptr_eq s.closure
          (Conv NONE [Conv NONE [nat_to_v gen; nat_to_v id];
                      s.compiler_state; decs_v]) refs po (:'ffi)
    | _ => po
End -/
def eval_fail_ptr_eq {φ : Type} (vs : List v) (es : Option eval_state) (refs : store v)
    (po : Nat → Nat → Prop) (t : itself φ) :=
  match es,vs with
  | some (EvalRun s), [Env _ (g,i),dv] =>
    closure_ptr_eq s.closure (Conv none [Conv none [nat_to_v g,nat_to_v i],s.compiler_state,dv]) refs po t
  | _,_ => po
/- HOL4: Definition eval_result_def:
  eval_result (es : eval_state option) x =
    match es with
    | SOME (EvalRun _) => Conv NONE [x; Litv (StrLit «»)]
    | _ => x
End -/
def eval_result (es : Option eval_state) (x : v) :=
  match es with
  | some (EvalRun _) => Conv none [x,Litv (StrLit (mlit ""))]
  | _ => x
/- HOL4: Definition reset_env_generation_def:
  reset_env_generation (prior_es : eval_state option)
                       (es : eval_state option) =
    match (prior_es,es) with
    | (SOME (EvalDecs prior_s'),SOME (EvalDecs s')) =>
      (match (prior_s'.env_id_counter,s'.env_id_counter) with
         ((cur_gen,next_id,v5),v6,v8,next_gen) =>
           SOME
             (EvalDecs
                (s' with env_id_counter := (cur_gen,next_id,next_gen))))
    | (SOME (EvalRun prior_s'),SOME (EvalRun s')) =>
      (match (prior_s'.env_id_counter,s'.env_id_counter) with
         ((cur_gen,next_id,v5),v6,v8,next_gen) =>
           SOME
             (EvalRun
                (s' with env_id_counter := (cur_gen,next_id,next_gen))))
    | (SOME (EvalOracle prior_s),SOME (EvalOracle s)) =>
      SOME (EvalOracle (s with generation := prior_s.generation))
    | _ => es
End -/
def reset_env_generation (prev es : Option eval_state) : Option eval_state :=
  let restore (p s : eval_decs_state) :=
    {s with env_id_counter := (p.env_id_counter.1,p.env_id_counter.2.1,s.env_id_counter.2.2)}
  match prev,es with
  | some (EvalDecs p),some (EvalDecs s) => some (EvalDecs (restore p s))
  | some (EvalRun p),some (EvalRun s) => some (EvalRun (restore p s))
  | some (EvalOracle p),some (EvalOracle s) => some (EvalOracle {s with generation := p.generation})
  | _,_ => es
/- HOL4: Definition fix_clock_def:
  fix_clock (s:'ffi state) ((s':'ffi state),res) =
    (s' with clock := if s'.clock ≤ s.clock then s'.clock else s.clock, res)
End -/
def fix_clock {α γ : Type} (s : state α) : state α × γ → state α × γ
  | (s', res) => ({ s' with clock := if s'.clock ≤ s.clock then s'.clock else s.clock }, res)
/- HOL4: Definition dec_clock_def:
  dec_clock (s:'ffi state) = (s with clock := s.clock − 1)
End -/
def dec_clock {α : Type} (s : state α) : state α := { s with clock := s.clock - 1 }
/- HOL4: Definition do_eval_res_def:
  do_eval_res vs (s:'ffi state) :
    'ffi state # (v sem_env # dec list, v) result =
    match do_eval vs s.eval_state with
    | SOME (env1,decs,es1) =>
        (s with <| eval_state := es1
                 ; ptr_eq_oracle := shift_seq 1 s.ptr_eq_oracle |>,
         Rval (env1,decs))
    | NONE =>
      match s.eval_state with
      | SOME (EvalRun r) =>
        (match do_eval_run vs r with
         | SOME (INR (env1,decs,r1)) =>
             (s with <| eval_state := SOME (EvalRun r1)
                      ; ptr_eq_oracle := shift_seq 1 s.ptr_eq_oracle |>,
              Rval (env1,decs))
         | _ => (s,Rerr (Rabort Rtype_error)))
      | _ => (s,Rerr (Rabort Rtype_error))
End -/
def do_eval_res {φ : Type} (vs : List v) (s : state φ) : state φ × result (sem_env v × List dec) v :=
  let ok (env : sem_env v) (ds : List dec) (es : Option eval_state) :=
    ({s with eval_state := es, ptr_eq_oracle := shift_seq 1 s.ptr_eq_oracle}, (Rval (env,ds) : result _ v))
  match do_eval vs s.eval_state with
  | some (env,ds,es) => ok env ds es
  | none =>
    match s.eval_state with
    | some (EvalRun r) =>
      match do_eval_run vs r with
      | some (.inr (env,ds,r')) => ok env ds (some (EvalRun r'))
      | _ => (s,Rerr (Rabort Rtype_error))
    | _ => (s,Rerr (Rabort Rtype_error))

namespace Aux
theorem fix_clock_le {α γ : Type} {s : state α} {x : state α × γ} {s' : state α} {r : γ}
    (h : fix_clock s x = (s', r)) : s'.clock ≤ s.clock := by
  obtain ⟨s0, r0⟩ := x
  simp only [fix_clock, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  dsimp only
  split <;> omega

theorem dec_clock_clock {α : Type} (s : state α) : (dec_clock s).clock = s.clock - 1 := rfl
set_option hygiene false in
macro "evalSem_decr" : tactic => `(tactic| (
  all_goals (
    (try have hc := evalSem.Aux.fix_clock_le h)
    (try have hc1 := evalSem.Aux.fix_clock_le h1)
    (try have hl' := _root_.Aux.do_log_exp hl)
    (try subst hl')
    (try have hi' := _root_.Aux.do_if_exp hi)
    (try rcases hi' with rfl | rfl)
    (try have hp := _root_.Aux.list_sizeOf_pos pes)
    (try have hp1 := _root_.Aux.list_sizeOf_pos es)
    (try have hp2 := _root_.Aux.list_sizeOf_pos ds)
    all_goals (
      (try simp only [evalSem.Aux.dec_clock_clock, REVERSE, _root_.Aux.sizeOf_reverse] at *)
      first
      | (apply Prod.Lex.right; simp <;> omega)
      | (apply Prod.Lex.left; omega)
      | (apply _root_.Aux.lex_le <;> (first | omega | (simp <;> omega)))))))

end Aux
/- HOL4: Definition evaluate_def[nocompute]:
  evaluate st env [] = ((st:'ffi state),Rval [])
  ∧
  evaluate st env (e1::e2::es) =
    (match fix_clock st (evaluate st env [e1]) with
       (st',Rval v1) =>
         (match evaluate st' env (e2::es) with
            (st'',Rval vs) => (st'',Rval (HD v1::vs))
          | (st'',Rerr v8) => (st'',Rerr v8))
     | (st',Rerr v10) => (st',Rerr v10))
  ∧
  evaluate st env [Lit l] = (st,Rval [Litv l])
  ∧
  evaluate st env [Raise e] =
    (match evaluate st env [e] with
       (st',Rval v) => (st',Rerr (Rraise (HD v)))
     | (st',Rerr v8) => (st',Rerr v8))
  ∧
  evaluate st env [Handle e pes] =
    (match fix_clock st (evaluate st env [e]) with
       (st',Rval v7) => (st',Rval v7)
     | (st',Rerr (Rraise v)) =>
       if can_pmatch_all env.c st'.refs (MAP FST pes) v then
         evaluate_match st' env v pes v
       else (st',Rerr (Rabort Rtype_error))
     | (st',Rerr (Rabort v12)) => (st',Rerr (Rabort v12)))
  ∧
  evaluate st env [Con cn es] =
    (if do_con_check env.c cn (LENGTH es) then
       match evaluate st env (REVERSE es) with
         (st',Rval vs) =>
           (match build_conv env.c cn (REVERSE vs) with
              NONE => (st',Rerr (Rabort Rtype_error))
            | SOME v => (st',Rval [v]))
       | (st',Rerr v8) => (st',Rerr v8)
     else (st,Rerr (Rabort Rtype_error)))
  ∧
  evaluate st env [Var n] =
    (match nsLookup env.v n with
       NONE => (st,Rerr (Rabort Rtype_error))
     | SOME v => (st,Rval [v]))
  ∧
  evaluate st env [Fun x e] = (st,Rval [Closure env x e])
  ∧
  evaluate st env [App op es] =
   (match fix_clock st (evaluate st env (REVERSE es)) with
    (st', Rval vs) =>
    if op = Opapp then
        (match do_opapp (REVERSE vs) with
          | SOME (env',e) =>
            if st'.clock = 0 then
              (st', Rerr (Rabort Rtimeout_error))
            else
              evaluate (dec_clock st') env'  [e]
        | NONE => (st', Rerr (Rabort Rtype_error))
        )
    else if op = ThunkOp ForceThunk then
        (match dest_thunk (REVERSE vs) st'.refs with
         | BadRef => (st', Rerr (Rabort Rtype_error))
         | NotThunk => (st', Rerr (Rabort Rtype_error))
         | IsThunk Evaluated v => (st', Rval [v])
         | IsThunk NotEvaluated f =>
            (match do_opapp [f; Conv NONE []] with
             | SOME (env',e) =>
                 if st'.clock = 0 then (st', Rerr (Rabort Rtimeout_error)) else
                   (match evaluate (dec_clock st') env' [e] with
                    | (st2, Rval vs2) =>
                        (match update_thunk (REVERSE vs) st2.refs vs2 with
                         | NONE => (st2, Rerr (Rabort Rtype_error))
                         | SOME refs => (st2 with refs := refs, Rval vs2))
                    | (st2, Rerr e) => (st2, Rerr e))
             | NONE => (st', Rerr (Rabort Rtype_error))))
    else if op = Eval then
      (match do_eval_init (REVERSE vs) st'.eval_state (:'ffi) with
       | SOME es => (st' with eval_state := SOME es, Rval [Conv NONE []])
       | NONE =>
       match do_eval_fail (REVERSE vs) st'.eval_state with
       | SOME v =>
           (st' with ptr_eq_oracle :=
              eval_fail_ptr_eq (REVERSE vs) st'.eval_state st'.refs
                st'.ptr_eq_oracle (:'ffi), Rval [v])
       | NONE =>
        (match fix_clock st' (do_eval_res (REVERSE vs) st') with
          (st1, Rval (env1, decs)) =>
            if st1.clock = 0 then
              (st1, Rerr (Rabort Rtimeout_error))
            else
              (case fix_clock (dec_clock st1)
                      (evaluate_decs (dec_clock st1) env1 decs) of
                (st2, Rval env2) => (case declare_env st2.eval_state
                  (extend_dec_env env2 env1) of
                  | SOME (x, es2) => (( st2 with<| eval_state :=
                    (reset_env_generation st'.eval_state es2) |>),
                    Rval [eval_result st'.eval_state x])
                | NONE => (st2, Rerr (Rabort Rtype_error)))
              | (st2, Rerr (Rabort a)) => (st2, Rerr (Rabort a))
              | (st2, Rerr e) => (( st2 with<| eval_state :=
                  (reset_env_generation st'.eval_state st2.eval_state) |>), Rerr e))
        | (st1, Rerr e) => (st1, Rerr e)))
    else if op = PtrEq then
       (match REVERSE vs with
          [v1; v2] =>
            (match do_eq v1 v2 with
               Eq_type_error => (st', Rerr (Rabort Rtype_error))
             | Eq_val b =>
                 (st' with ptr_eq_oracle :=
                    (0 =+ shift_seq 1 (st'.ptr_eq_oracle 0)) st'.ptr_eq_oracle,
                  Rval [Boolv (b ∧ st'.ptr_eq_oracle 0 0)]))
        | _ => (st', Rerr (Rabort Rtype_error)))
    else
        (match do_app (st'.refs,st'.ffi) op (REVERSE vs) with
          NONE => (st', Rerr (Rabort Rtype_error))
        | SOME ((refs,ffi),r) =>
            (( st' with<| refs := refs; ffi := ffi |>), list_result r))
    | res => res)
  ∧
  evaluate st env [Log lop e1 e2] =
    (match fix_clock st (evaluate st env [e1]) with
       (st',Rval v1) =>
         (match do_log lop (HD v1) e2 with
            NONE => (st',Rerr (Rabort Rtype_error))
          | SOME (Exp e) => evaluate st' env [e]
          | SOME (Val v) => (st',Rval [v]))
     | (st',Rerr v9) => (st',Rerr v9))
  ∧
  evaluate st env [If e1 e2 e3] =
    (match fix_clock st (evaluate st env [e1]) with
       (st',Rval v) =>
         (match do_if (HD v) e2 e3 with
            NONE => (st',Rerr (Rabort Rtype_error))
          | SOME e => evaluate st' env [e])
     | (st',Rerr v8) => (st',Rerr v8))
  ∧
  evaluate st env [Mat e pes] =
    (match fix_clock st (evaluate st env [e]) with
       (st',Rval v) =>
         if can_pmatch_all env.c st'.refs (MAP FST pes) (HD v) then
           evaluate_match st' env (HD v) pes bind_exn_v
         else (st',Rerr (Rabort Rtype_error))
     | (st',Rerr v8) => (st',Rerr v8))
  ∧
  evaluate st env [Let xo e1 e2] =
    (match fix_clock st (evaluate st env [e1]) with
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
    (match open_dec_env path env with
       NONE => (st,Rerr (Rabort Rtype_error))
     | SOME opened => evaluate st (extend_dec_env opened env) [e])
  ∧
  evaluate st env [Assert e sa] =
    (match evaluate st env [e] with
       (st',Rval v) =>
         if check_shape env.c sa (HD v) then (st',Rval v)
         else (st',Rerr (Rabort Rtype_error))
     | (st',Rerr err) => (st',Rerr err))
  ∧
  evaluate_match st env v [] err_v = (st,Rerr (Rraise err_v))
  ∧
  evaluate_match st env v ((p,e)::pes) err_v =
    (if ALL_DISTINCT (pat_bindings p) then
       match pmatch env.c st.refs p v [] with
         No_match => evaluate_match st env v pes err_v
       | Match_type_error => (st,Rerr (Rabort Rtype_error))
       | Match env_v' =>
         evaluate st (env with v := nsAppend (alist_to_ns env_v') env.v) [e]
     else (st,Rerr (Rabort Rtype_error)))
  ∧
  evaluate_decs st env [] = (st,Rval <|v := nsEmpty; c := nsEmpty|>)
  ∧
  evaluate_decs st env (d1::d2::ds) =
    (match fix_clock st (evaluate_decs st env [d1]) with
       (st1,Rval env1) =>
         (match evaluate_decs st1 (extend_dec_env env1 env) (d2::ds) with
            (st2,r) => (st2,combine_dec_result env1 r))
     | (st1,Rerr v7) => (st1,Rerr v7))
  ∧
  (* Check constructor applications in their lexical scope, even in bodies
     that this declaration does not evaluate. *)
  evaluate_decs st env [Dlet locs p e] =
    (if ALL_DISTINCT (pat_bindings p) ∧
        check_exp_constructors env.c e
     then
       match evaluate st env [e] with
         (st',Rval v) =>
           (st',
            match pmatch env.c st'.refs p (HD v) [] with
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
    (match declare_env st.eval_state env with
       NONE => (st,Rerr (Rabort Rtype_error))
     | SOME (x,es') =>
       (st with eval_state := es',Rval <|v := nsSing n x; c := nsEmpty|>))
  ∧
  evaluate_decs st env [Dexn locs cn ts] =
    (st with next_exn_stamp := st.next_exn_stamp + 1,
     Rval
       [HOL4 proof text removed]
         c := nsSing cn (LENGTH ts,ExnStamp st.next_exn_stamp)|>)
  ∧
  evaluate_decs st env [Dopen locs path] =
    (match open_dec_env path env with
       NONE => (st,Rerr (Rabort Rtype_error))
     | SOME opened => (st,Rval opened))
  ∧
  evaluate_decs st env [Dmod mn ds] =
    (match evaluate_decs st env ds with
       (st',r) =>
         (st',
          match r with
            | Rval env' =>
              Rval <|v := nsLift mn env'.v; c := nsLift mn env'.c|>
          | Rerr err => Rerr err))
  ∧
  evaluate_decs st env [Dlocal lds ds] =
    match fix_clock st (evaluate_decs st env lds) with
      (st1,Rval env1) => evaluate_decs st1 (extend_dec_env env1 env) ds
    | (st1,Rerr v7) => (st1,Rerr v7) -/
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
        match do_eval_init (REVERSE vs) st'.eval_state (itself.the_value : itself φ) with
        | some es => ({ st' with eval_state := some es }, Rval [Conv none []])
        | none =>
          match do_eval_fail (REVERSE vs) st'.eval_state with
          | some x => ({st' with ptr_eq_oracle := eval_fail_ptr_eq (REVERSE vs) st'.eval_state st'.refs st'.ptr_eq_oracle (itself.the_value : itself φ)}, Rval [x])
          | none =>
            match h1 : fix_clock st' (do_eval_res (REVERSE vs) st') with
            | (st1, Rval (env1, decs)) =>
              if st1.clock = 0 then (st1, Rerr (Rabort Rtimeout_error))
              else
                match fix_clock (dec_clock st1) (evaluate_decs (dec_clock st1) env1 decs) with
                | (st2, Rval env2) =>
                  match declare_env st2.eval_state (extend_dec_env env2 env1) with
                  | some (x, es2) =>
                    ({ st2 with eval_state := reset_env_generation st'.eval_state es2 },
                     Rval [eval_result st'.eval_state x])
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
decreasing_by evalSem_decr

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
decreasing_by evalSem_decr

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
decreasing_by evalSem_decr
end
/- HOL4: Definition evaluate_prog_with_clock_def:
  evaluate_prog_with_clock (st:'ffi state) env k prog =
    let (st',r) =
      evaluate_decs (st with clock := k) env prog
    in (st'.ffi,r)
End -/
def evaluate_prog_with_clock {φ : Type} (st : state φ)
    (env : semanticPrimitives.sem_env semanticPrimitives.v) (k : Nat) (prog : List dec) :
    ffi_state φ × result (semanticPrimitives.sem_env semanticPrimitives.v) semanticPrimitives.v :=
  match evaluate_decs { st with clock := k } env prog with
  | (st', r) => (st'.ffi, r)
/- HOL4: Definition semantics_determ_def:
  (semantics_determ (st:'ffi state) env prog (Terminate outcome io_list) ⇔
    (* there is a clock for which evaluation terminates, either internally or via
       FFI, and the accumulated io events match the given io_list *)
    (?k ffi r.
      evaluate_prog_with_clock st env k prog = (ffi,r) ∧
      (match r with
       | Rerr (Rabort (Rffi_error outcome')) =>
         outcome = FFI_outcome (outcome')
       | r => r ≠ Rerr (Rabort Rtimeout_error) ∧ outcome = Success) ∧
      (io_list = ffi.io_events) ∧
      (r ≠ Rerr (Rabort Rtype_error)))) ∧
  (semantics_determ st env prog (Diverge io_trace) ⇔
    (* for all clocks, evaluation times out *)
    (!k. ?ffi.
      (evaluate_prog_with_clock st env k prog =
          (ffi, Rerr (Rabort Rtimeout_error)))) ∧
    (* the io_trace is the least upper bound of the set of traces
       produced for each clock *)
     lprefix_lub
       (IMAGE
         (λk. fromList (FST (evaluate_prog_with_clock st env k prog)).io_events)
         UNIV)
       io_trace) ∧
  (semantics_determ st env prog Fail ⇔
    (* there is a clock for which evaluation produces a runtime type error *)
    ∃k.
      SND(evaluate_prog_with_clock st env k prog) = Rerr (Rabort Rtype_error))
End -/
def semantics_determ {φ : Type} (st : state φ)
    (env : semanticPrimitives.sem_env semanticPrimitives.v) (prog : List dec) : behaviour → Prop
  | Terminate oc io_list =>
    ∃ k f r,
      evaluate_prog_with_clock st env k prog = (f, r) ∧
      (match r with
       | Rerr (Rabort (Rffi_error outcome')) => oc = FFI_outcome outcome'
       | r => r ≠ Rerr (Rabort Rtimeout_error) ∧ oc = Success) ∧
      io_list = f.io_events ∧
      r ≠ Rerr (Rabort Rtype_error)
  | Diverge io_trace =>
    (∀ k, ∃ f, evaluate_prog_with_clock st env k prog = (f, Rerr (Rabort Rtimeout_error))) ∧
    lprefix_lub
      (IMAGE (fun k => llist.fromList (evaluate_prog_with_clock st env k prog).1.io_events) UNIV)
      io_trace
  | Fail => ∃ k, (evaluate_prog_with_clock st env k prog).2 = Rerr (Rabort Rtype_error)
/- HOL4: Definition semantics_def:
  semantics (st:'ffi state) env prog b ⇔
    (* the pointer equality oracle is adversarial: a program behaves as it does
       under some oracle *)
    ∃po. semantics_determ (st with ptr_eq_oracle := po) env prog b
End -/
def semantics {φ : Type} (st : state φ) (env : sem_env v) (prog : List dec) (b : behaviour) :=
  ∃ po, semantics_determ {st with ptr_eq_oracle := po} env prog b


/- HOL4: ∀a0 a1 a2 a3 a4 f. eval_decs_state_CASE (eval_decs_state a0 a1 a2 a3 a4) f = f a0 a1 a2 a3 a4 -/
abbrev eval_decs_state_CASE {α : Type} (x : eval_decs_state) :=
  @eval_decs_state.casesOn (fun _ => α) x

/- HOL4: ∀f1 f v p f0 v0. eval_decs_state f v p f0 v0 with compiler updated_by f1 = eval_decs_state (f1 f) v p f0 v0 -/
def eval_decs_state.compiler_fupd (g : (compiler_fun) → (compiler_fun)) (x : eval_decs_state) :=
  {x with compiler := g x.compiler}

/- HOL4: ∀f1 f v p f0 v0. eval_decs_state f v p f0 v0 with compiler_state updated_by f1 = eval_decs_state f (f1 v) p f0 v0 -/
def eval_decs_state.compiler_state_fupd (g : (v) → (v)) (x : eval_decs_state) :=
  {x with compiler_state := g x.compiler_state}

/- HOL4: ∀f1 f v p f0 v0. eval_decs_state f v p f0 v0 with env_id_counter updated_by f1 = eval_decs_state f v (f1 p) f0 v0 -/
def eval_decs_state.env_id_counter_fupd (g : (Nat × Nat × Nat) → (Nat × Nat × Nat)) (x : eval_decs_state) :=
  {x with env_id_counter := g x.env_id_counter}

/- HOL4: ∀f1 f v p f0 v0. eval_decs_state f v p f0 v0 with decode_decs updated_by f1 = eval_decs_state f v p (f1 f0) v0 -/
def eval_decs_state.decode_decs_fupd (g : (v → Option (List dec)) → (v → Option (List dec))) (x : eval_decs_state) :=
  {x with decode_decs := g x.decode_decs}

/- HOL4: ∀f1 f v p f0 v0. eval_decs_state f v p f0 v0 with closure updated_by f1 = eval_decs_state f v p f0 (f1 v0) -/
def eval_decs_state.closure_fupd (g : (v) → (v)) (x : eval_decs_state) :=
  {x with closure := g x.closure}

/- HOL4: ∀a0 a1 a2 a3 a4.
    eval_decs_state_size (eval_decs_state a0 a1 a2 a3 a4) =
    1 + (v_size a1 + (pair_size (λx. x) (pair_size (λx. x) (λx. x)) a2 + v_size a4)) -/
def eval_decs_state_size : eval_decs_state → Nat
  | ⟨a0,a1,a2,a3,a4⟩ => 1 + (v_size a1 + (pair_size (fun x => x) (pair_size (fun x => x) (fun x => x)) a2 + v_size a4))

/- HOL4: ∀a0 a1 a2 a3 f. eval_oracle_state_CASE (eval_oracle_state a0 a1 a2 a3) f = f a0 a1 a2 a3 -/
abbrev eval_oracle_state_CASE {α : Type} (x : eval_oracle_state) :=
  @eval_oracle_state.casesOn (fun _ => α) x

/- HOL4: ∀f1 f f0 l n. eval_oracle_state f f0 l n with oracle updated_by f1 = eval_oracle_state (f1 f) f0 l n -/
def eval_oracle_state.oracle_fupd (g : (eval_oracle_fun) → (eval_oracle_fun)) (x : eval_oracle_state) :=
  {x with oracle := g x.oracle}

/- HOL4: ∀f1 f f0 l n. eval_oracle_state f f0 l n with custom_do_eval updated_by f1 = eval_oracle_state f (f1 f0) l n -/
def eval_oracle_state.custom_do_eval_fupd (g : (List v → eval_oracle_fun → Option ((Nat × Nat) × eval_oracle_fun × List dec)) → (List v → eval_oracle_fun → Option ((Nat × Nat) × eval_oracle_fun × List dec))) (x : eval_oracle_state) :=
  {x with custom_do_eval := g x.custom_do_eval}

/- HOL4: ∀f1 f f0 l n. eval_oracle_state f f0 l n with envs updated_by f1 = eval_oracle_state f f0 (f1 l) n -/
def eval_oracle_state.envs_fupd (g : (List (List (sem_env v))) → (List (List (sem_env v)))) (x : eval_oracle_state) :=
  {x with envs := g x.envs}

/- HOL4: ∀f1 f f0 l n. eval_oracle_state f f0 l n with generation updated_by f1 = eval_oracle_state f f0 l (f1 n) -/
def eval_oracle_state.generation_fupd (g : (Nat) → (Nat)) (x : eval_oracle_state) :=
  {x with generation := g x.generation}

/- HOL4: ∀a0 a1 a2 a3.
    eval_oracle_state_size (eval_oracle_state a0 a1 a2 a3) = 1 + (list_size (list_size (sem_env_size v_size)) a2 + a3) -/
def eval_oracle_state_size : eval_oracle_state → Nat
  | ⟨a0,a1,a2,a3⟩ => 1 + (list_size (list_size (sem_env_size v_size)) a2 + a3)

/- HOL4: (∀a0 f f0 f1 f2. eval_state_CASE (EvalDecs a0) f f0 f1 f2 = f a0) ∧
  (∀a0 f f0 f1 f2. eval_state_CASE (EvalOracle a0) f f0 f1 f2 = f0 a0) ∧
  (∀a0 f f0 f1 f2. eval_state_CASE (EvalRun a0) f f0 f1 f2 = f1 a0) ∧
  ∀a0 f f0 f1 f2. eval_state_CASE (EvalPending a0) f f0 f1 f2 = f2 a0 -/
abbrev eval_state_CASE {α : Type} (x : eval_state) :=
  @eval_state.casesOn (fun _ => α) x

/- HOL4: (∀a0. eval_state_size (EvalDecs a0) = 1 + eval_decs_state_size a0) ∧
  (∀a0. eval_state_size (EvalOracle a0) = 1 + eval_oracle_state_size a0) ∧
  (∀a0. eval_state_size (EvalRun a0) = 1 + eval_decs_state_size a0) ∧
  ∀a0. eval_state_size (EvalPending a0) = 1 + eval_decs_state_size a0 -/
def eval_state_size : eval_state → Nat
  | .EvalDecs a0 => 1 + eval_decs_state_size a0
  | .EvalOracle a0 => 1 + eval_oracle_state_size a0
  | .EvalRun a0 => 1 + eval_decs_state_size a0
  | .EvalPending a0 => 1 + eval_decs_state_size a0

/- HOL4: ∀a0 a1 a2 a3 a4 a5 a6 f. state_CASE (state a0 a1 a2 a3 a4 a5 a6) f = f a0 a1 a2 a3 a4 a5 a6 -/
abbrev state_CASE {φ : Type} {α : Type} (x : state φ) :=
  @state.casesOn φ (fun _ => α) x

/- HOL4: ∀f1 n l f n0 n1 $o f0. state n l f n0 n1 $o f0 with clock updated_by f1 = state (f1 n) l f n0 n1 $o f0 -/
def state.clock_fupd {φ : Type} (g : (Nat) → (Nat)) (x : state φ) :=
  {x with clock := g x.clock}

/- HOL4: ∀f1 n l f n0 n1 $o f0. state n l f n0 n1 $o f0 with refs updated_by f1 = state n (f1 l) f n0 n1 $o f0 -/
def state.refs_fupd {φ : Type} (g : (store v) → (store v)) (x : state φ) :=
  {x with refs := g x.refs}

/- HOL4: ∀f1 n l f n0 n1 $o f0. state n l f n0 n1 $o f0 with ffi updated_by f1 = state n l (f1 f) n0 n1 $o f0 -/
def state.ffi_fupd {φ φ' : Type} (g : (ffi_state φ) → (ffi_state φ')) (x : state φ) : state φ' :=
  { clock := x.clock, refs := x.refs, ffi := g x.ffi,
    next_type_stamp := x.next_type_stamp, next_exn_stamp := x.next_exn_stamp,
    eval_state := x.eval_state, ptr_eq_oracle := x.ptr_eq_oracle }

/- HOL4: ∀f1 n l f n0 n1 $o f0. state n l f n0 n1 $o f0 with next_type_stamp updated_by f1 = state n l f (f1 n0) n1 $o f0 -/
def state.next_type_stamp_fupd {φ : Type} (g : (Nat) → (Nat)) (x : state φ) :=
  {x with next_type_stamp := g x.next_type_stamp}

/- HOL4: ∀f1 n l f n0 n1 $o f0. state n l f n0 n1 $o f0 with next_exn_stamp updated_by f1 = state n l f n0 (f1 n1) $o f0 -/
def state.next_exn_stamp_fupd {φ : Type} (g : (Nat) → (Nat)) (x : state φ) :=
  {x with next_exn_stamp := g x.next_exn_stamp}

/- HOL4: ∀f1 n l f n0 n1 $o f0. state n l f n0 n1 $o f0 with eval_state updated_by f1 = state n l f n0 n1 (f1 $o) f0 -/
def state.eval_state_fupd {φ : Type} (g : (Option evalSem.eval_state) → (Option evalSem.eval_state)) (x : state φ) :=
  {x with eval_state := g x.eval_state}

/- HOL4: ∀f1 n l f n0 n1 $o f0. state n l f n0 n1 $o f0 with ptr_eq_oracle updated_by f1 = state n l f n0 n1 $o (f1 f0) -/
def state.ptr_eq_oracle_fupd {φ : Type} (g : (Nat → Nat → Prop) → (Nat → Nat → Prop)) (x : state φ) :=
  {x with ptr_eq_oracle := g x.ptr_eq_oracle}

/- HOL4: ∀f0 a0 a1 a2 a3 a4 a5 a6.
    state_size f0 (state a0 a1 a2 a3 a4 a5 a6) =
    1 +
    (a0 + (list_size (store_v_size v_size) a1 + (ffi_state_size f0 a2 + (a3 + (a4 + option_size eval_state_size a5))))) -/
def state_size {φ : Type} (f0 : φ → Nat) : state φ → Nat
  | ⟨a0,a1,a2,a3,a4,a5,a6⟩ => 1 + (a0 + (list_size (store_v_size v_size) a1 + (ffi_state_size f0 a2 + (a3 + (a4 + option_size eval_state_size a5)))))

/- HOL4: evalSem$eval_decs_state_CONS representation type -/
private abbrev eval_decs_state_repr :=
  (compiler_fun × v × (Nat × Nat × Nat) × (v → Option (List dec)) × v)

/- HOL4: (∀a. eval_decs_state_ABS (eval_decs_state_REP a) = a) ∧ ∀r. (λx. T) r ⇔ eval_decs_state_REP (eval_decs_state_ABS r) = r -/
opaque eval_decs_state_bij : HOL.Aux.DatatypeBijection eval_decs_state_repr eval_decs_state := {
  abs := fun
    | (x0, x1, x2, x3, x4) => .mk x0 x1 x2 x3 x4
  rep := fun
    | .mk x0 x1 x2 x3 x4 => (x0, x1, x2, x3, x4)
  abs_rep := by intro a; cases a <;> rfl
  rep_abs := by
    intro r
    rcases r with ⟨x0, x1, x2, x3, x4⟩ <;> rfl
}

/- HOL4: evalSem$eval_decs_state_ABS -/
def eval_decs_state_ABS := (eval_decs_state_bij).abs

/- HOL4: evalSem$eval_decs_state_REP -/
def eval_decs_state_REP := (eval_decs_state_bij).rep

/- HOL4: eval_decs_state_CONS = eval_decs_state_ABS -/
abbrev eval_decs_state_CONS := eval_decs_state_ABS

/- HOL4: evalSem$eval_oracle_state_CONS representation type -/
private abbrev eval_oracle_state_repr :=
  (eval_oracle_fun × (List v → eval_oracle_fun → Option ((Nat × Nat) × eval_oracle_fun × List dec)) × List (List (sem_env v)) × Nat)

/- HOL4: (∀a. eval_oracle_state_ABS (eval_oracle_state_REP a) = a) ∧ ∀r. (λx. T) r ⇔ eval_oracle_state_REP (eval_oracle_state_ABS r) = r -/
opaque eval_oracle_state_bij : HOL.Aux.DatatypeBijection eval_oracle_state_repr eval_oracle_state := {
  abs := fun
    | (x0, x1, x2, x3) => .mk x0 x1 x2 x3
  rep := fun
    | .mk x0 x1 x2 x3 => (x0, x1, x2, x3)
  abs_rep := by intro a; cases a <;> rfl
  rep_abs := by
    intro r
    rcases r with ⟨x0, x1, x2, x3⟩ <;> rfl
}

/- HOL4: evalSem$eval_oracle_state_ABS -/
def eval_oracle_state_ABS := (eval_oracle_state_bij).abs

/- HOL4: evalSem$eval_oracle_state_REP -/
def eval_oracle_state_REP := (eval_oracle_state_bij).rep

/- HOL4: eval_oracle_state_CONS = eval_oracle_state_ABS -/
abbrev eval_oracle_state_CONS := eval_oracle_state_ABS

/- HOL4: evalSem$eval_state_CONS representation type -/
private abbrev eval_state_repr :=
  (eval_decs_state) ⊕
  (eval_oracle_state) ⊕
  (eval_decs_state) ⊕
  (eval_decs_state)

/- HOL4: (∀a. eval_state_ABS (eval_state_REP a) = a) ∧ ∀r. (λx. T) r ⇔ eval_state_REP (eval_state_ABS r) = r -/
opaque eval_state_bij : HOL.Aux.DatatypeBijection eval_state_repr eval_state := {
  abs := fun
    | .inl x0 => .EvalDecs x0
    | .inr (.inl x0) => .EvalOracle x0
    | .inr (.inr (.inl x0)) => .EvalRun x0
    | .inr (.inr (.inr x0)) => .EvalPending x0
  rep := fun
    | .EvalDecs x0 => .inl x0
    | .EvalOracle x0 => .inr (.inl x0)
    | .EvalRun x0 => .inr (.inr (.inl x0))
    | .EvalPending x0 => .inr (.inr (.inr x0))
  abs_rep := by intro a; cases a <;> rfl
  rep_abs := by
    intro r
    rcases r with x0 | x0 | x0 | x0 <;> rfl
}

/- HOL4: evalSem$eval_state_ABS -/
def eval_state_ABS := (eval_state_bij).abs

/- HOL4: evalSem$eval_state_REP -/
def eval_state_REP := (eval_state_bij).rep

/- HOL4: eval_state_CONS = eval_state_ABS -/
abbrev eval_state_CONS := eval_state_ABS

/- HOL4: evalSem$state_CONS representation type -/
private abbrev state_repr (φ : Type) :=
  (Nat × store v × ffi_state φ × Nat × Nat × Option evalSem.eval_state × (Nat → Nat → Prop))

/- HOL4: (∀a. state_ABS (state_REP a) = a) ∧ ∀r. (λx. T) r ⇔ state_REP (state_ABS r) = r -/
opaque state_bij {φ : Type} : HOL.Aux.DatatypeBijection (state_repr φ) (state φ) := {
  abs := fun
    | (x0, x1, x2, x3, x4, x5, x6) => .mk x0 x1 x2 x3 x4 x5 x6
  rep := fun
    | .mk x0 x1 x2 x3 x4 x5 x6 => (x0, x1, x2, x3, x4, x5, x6)
  abs_rep := by intro a; cases a <;> rfl
  rep_abs := by
    intro r
    rcases r with ⟨x0, x1, x2, x3, x4, x5, x6⟩ <;> rfl
}

/- HOL4: evalSem$state_ABS -/
def state_ABS {φ : Type} := (state_bij (φ := φ)).abs

/- HOL4: evalSem$state_REP -/
def state_REP {φ : Type} := (state_bij (φ := φ)).rep

/- HOL4: state_CONS = state_ABS -/
abbrev state_CONS {φ : Type} := state_ABS (φ := φ)
/- HOL4: fix_clock (s:'ffi state) x = (s1,res) ==> s1.clock <= s.clock -/
theorem fix_clock_IMP {φ γ : Type} [Nonempty φ] [Nonempty γ]
    (s : state φ) (x : state φ × γ) (s1 : state φ) (res : γ) :
    fix_clock s x = (s1,res) → s1.clock ≤ s.clock := by
  exact Aux.fix_clock_le

/-! Auxiliary clock lemmas (not HOL4 theorems). -/

mutual
theorem _root_.Aux.M8PartD.eval_clock {φ : Type} (st : state φ) (env : sem_env v) :
    ∀ (es : List exp), (evaluate st env es).1.clock ≤ st.clock
  | [] => by rw [evaluate]; exact Nat.le_refl _
  | e1 :: e2 :: es => by
    rw [evaluate]
    split
    · rename_i st' v1 h
      have hc := evalSem.Aux.fix_clock_le h
      have ih := Aux.M8PartD.eval_clock st' env (e2 :: es)
      split
      · rename_i h2; rw [h2] at ih; clk
      · rename_i h2; rw [h2] at ih; clk
    · rename_i st' v1 h
      have hc := evalSem.Aux.fix_clock_le h; clk
  | [Lit l] => by rw [evaluate]; exact Nat.le_refl _
  | [Raise e] => by
    rw [evaluate]
    have ih := Aux.M8PartD.eval_clock st env [e]
    split
    · rename_i h; rw [h] at ih; clk
    · rename_i h; rw [h] at ih; clk
  | [Handle e pes] => by
    rw [evaluate]
    split
    · rename_i st' v7 h; have hc := evalSem.Aux.fix_clock_le h; clk
    · rename_i st' x h
      have hc := evalSem.Aux.fix_clock_le h
      split
      · have ih := Aux.M8PartD.eval_match_clock st' env x pes x; clk
      · clk
    · rename_i st' a h; have hc := evalSem.Aux.fix_clock_le h; clk
  | [Con cn es] => by
    rw [evaluate]
    split
    · have ih := Aux.M8PartD.eval_clock st env (REVERSE es)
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
      have hc := evalSem.Aux.fix_clock_le h
      split
      · split
        · rename_i env' e _
          split
          · clk
          · have ih := Aux.M8PartD.eval_clock (dec_clock st') env' [e]; clk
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
              · have ih := Aux.M8PartD.eval_clock (dec_clock st') env' [e]
                split
                · rename_i h2; rw [h2] at ih; split <;> clk
                · rename_i h2; rw [h2] at ih; clk
            · clk
        · split
          · split
            · clk
            · split
              · clk
              · split
                · rename_i h1
                  have hc1 := evalSem.Aux.fix_clock_le h1
                  split
                  · clk
                  · split
                    · rename_i h2; have hc2 := evalSem.Aux.fix_clock_le h2; split <;> clk
                    · rename_i h2; have hc2 := evalSem.Aux.fix_clock_le h2; clk
                    · have hc2 := evalSem.Aux.fix_clock_le ‹fix_clock _ _ = _›; clk
                · rename_i h1; have hc1 := evalSem.Aux.fix_clock_le h1; clk
          · split
            · split
              · split <;> clk
              · clk
            · split <;> clk
    · exact evalSem.Aux.fix_clock_le (s' := (fix_clock st (evaluate st env (REVERSE es))).1)
        (r := (fix_clock st (evaluate st env (REVERSE es))).2) rfl
  | [Log lop e1 e2] => by
    rw [evaluate]
    split
    · rename_i st' v1 h
      have hc := evalSem.Aux.fix_clock_le h
      split
      · clk
      · have he := _root_.Aux.do_log_exp ‹do_log _ _ _ = some (Exp _)›
        rw [he]
        have ih := Aux.M8PartD.eval_clock st' env [e2]; clk
      · clk
    · rename_i st' v1 h
      have hc := evalSem.Aux.fix_clock_le h; clk
  | [If e1 e2 e3] => by
    rw [evaluate]
    split
    · rename_i st' x h
      have hc := evalSem.Aux.fix_clock_le h
      split
      · clk
      · rcases _root_.Aux.do_if_exp ‹do_if _ _ _ = some _› with he | he
        · rw [he]; have ih := Aux.M8PartD.eval_clock st' env [e2]; clk
        · rw [he]; have ih := Aux.M8PartD.eval_clock st' env [e3]; clk
    · rename_i st' v1 h
      have hc := evalSem.Aux.fix_clock_le h; clk
  | [Mat e pes] => by
    rw [evaluate]
    split
    · rename_i st' x h
      have hc := evalSem.Aux.fix_clock_le h
      split
      · have ih := Aux.M8PartD.eval_match_clock st' env (HD x) pes bind_exn_v; clk
      · clk
    · rename_i st' v1 h
      have hc := evalSem.Aux.fix_clock_le h; clk
  | [Let xo e1 e2] => by
    rw [evaluate]
    split
    · rename_i st' x h
      have hc := evalSem.Aux.fix_clock_le h
      have ih := Aux.M8PartD.eval_clock st' { env with v := nsOptBind xo (HD x) env.v } [e2]; clk
    · rename_i st' v1 h
      have hc := evalSem.Aux.fix_clock_le h; clk
  | [Letrec funs e] => by
    rw [evaluate]
    split
    · have ih := Aux.M8PartD.eval_clock st { env with v := build_rec_env funs env env.v } [e]; clk
    · clk
  | [Tannot e t] => by
    rw [evaluate]; exact Aux.M8PartD.eval_clock st env [e]
  | [Lannot e l] => by
    rw [evaluate]; exact Aux.M8PartD.eval_clock st env [e]
  | [Open path e] => by
    rw [evaluate]
    split
    · clk
    · rename_i opened _
      exact Aux.M8PartD.eval_clock st (extend_dec_env opened env) [e]
  | [Assert e sa] => by
    rw [evaluate]
    have ih := Aux.M8PartD.eval_clock st env [e]
    split
    · rename_i h; rw [h] at ih; split <;> clk
    · rename_i h; rw [h] at ih; clk
termination_by es => (st.clock, sizeOf es)
decreasing_by evalSem_decr

theorem _root_.Aux.M8PartD.eval_match_clock {φ : Type} (st : state φ) (env : sem_env v) (x : v) :
    ∀ (pes : List (pat × exp)) (err_v : v), (evaluate_match st env x pes err_v).1.clock ≤ st.clock
  | [], err_v => by rw [evaluate_match]; exact Nat.le_refl _
  | (p, e) :: pes, err_v => by
    rw [evaluate_match]
    split
    · split
      · have ih := Aux.M8PartD.eval_match_clock st env x pes err_v; clk
      · clk
      · rename_i env_v' _
        exact Aux.M8PartD.eval_clock st { env with v := nsAppend (alist_to_ns env_v') env.v } [e]
    · clk
termination_by pes => (st.clock, sizeOf pes)
decreasing_by evalSem_decr

theorem _root_.Aux.M8PartD.eval_decs_clock {φ : Type} (st : state φ) (env : sem_env v) :
    ∀ (ds : List dec), (evaluate_decs st env ds).1.clock ≤ st.clock
  | [] => by rw [evaluate_decs]; exact Nat.le_refl _
  | d1 :: d2 :: ds => by
    rw [evaluate_decs]
    split
    · rename_i st1 env1 h
      have hc := evalSem.Aux.fix_clock_le h
      have ih := Aux.M8PartD.eval_decs_clock st1 (extend_dec_env env1 env) (d2 :: ds)
      split
      rename_i h2; rw [h2] at ih; clk
    · rename_i st1 e h
      have hc := evalSem.Aux.fix_clock_le h; clk
  | [Dlet l p e] => by
    rw [evaluate_decs]
    split
    · have ih := Aux.M8PartD.eval_clock st env [e]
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
    have ih := Aux.M8PartD.eval_decs_clock st env ds
    split
    rename_i h; rw [h] at ih; clk
  | [Dlocal lds ds] => by
    rw [evaluate_decs]
    split
    · rename_i st1 env1 h
      have hc := evalSem.Aux.fix_clock_le h
      have ih := Aux.M8PartD.eval_decs_clock st1 (extend_dec_env env1 env) ds; clk
    · rename_i st1 e h
      have hc := evalSem.Aux.fix_clock_le h; clk
termination_by ds => (st.clock, sizeOf ds)
decreasing_by evalSem_decr
end

theorem _root_.Aux.M8PartD.fix_clock_id {α γ : Type} (s : state α) (x : state α × γ)
    (h : x.1.clock ≤ s.clock) : fix_clock s x = x := by
  obtain ⟨s0, r0⟩ := x
  simp only at h
  simp only [fix_clock, h, if_true]

theorem _root_.Aux.M8PartD.fix_clock_do_eval_res' {φ : Type} (s : state φ) (vs : List v) :
    fix_clock s (do_eval_res vs s) = do_eval_res vs s := by
  apply _root_.Aux.M8PartD.fix_clock_id
  unfold do_eval_res
  dsimp only
  repeat' split
  all_goals exact Nat.le_refl _

theorem _root_.Aux.M8PartD.fix_clock_eval {φ : Type} (s1 : state φ) (env : sem_env v) (e : List exp) :
    fix_clock s1 (evaluate s1 env e) = evaluate s1 env e :=
  _root_.Aux.M8PartD.fix_clock_id _ _ (_root_.Aux.M8PartD.eval_clock s1 env e)

theorem _root_.Aux.M8PartD.fix_clock_eval_decs {φ : Type} (s1 : state φ) (env : sem_env v) (ds : List dec) :
    fix_clock s1 (evaluate_decs s1 env ds) = evaluate_decs s1 env ds :=
  _root_.Aux.M8PartD.fix_clock_id _ _ (_root_.Aux.M8PartD.eval_decs_clock s1 env ds)

/- HOL4: (∀(s1:'ffi state) env e r s2.
     evaluate s1 env e = (s2,r) ⇒ s2.clock ≤ s1.clock) ∧
  (∀(s1:'ffi state) env v p v' r s2.
     evaluate_match s1 env v p v' = (s2,r) ⇒ s2.clock ≤ s1.clock) ∧
  (∀(s1:'ffi state) env ds r s2.
     evaluate_decs s1 env ds = (s2,r) ⇒ s2.clock ≤ s1.clock) -/
theorem evaluate_clock {φ : Type} [Nonempty φ] :
    (∀ (s1 : state φ) env e r s2, evaluate s1 env e = (s2,r) → s2.clock ≤ s1.clock) ∧
      (∀ (s1 : state φ) env v p v' r s2, evaluate_match s1 env v p v' = (s2,r) → s2.clock ≤ s1.clock) ∧
      ∀ (s1 : state φ) env ds r s2, evaluate_decs s1 env ds = (s2,r) → s2.clock ≤ s1.clock := by
  refine ⟨?_, ?_, ?_⟩
  · intro s1 env e r s2 h
    have := _root_.Aux.M8PartD.eval_clock s1 env e; rw [h] at this; exact this
  · intro s1 env x p v' r s2 h
    have := _root_.Aux.M8PartD.eval_match_clock s1 env x p v'; rw [h] at this; exact this
  · intro s1 env ds r s2 h
    have := _root_.Aux.M8PartD.eval_decs_clock s1 env ds; rw [h] at this; exact this

/- HOL4: fix_clock (s:'ffi state) (do_eval_res vs s) = do_eval_res vs s -/
theorem fix_clock_do_eval_res {φ : Type} [Nonempty φ] (s : state φ) (vs : List v) :
    fix_clock s (do_eval_res vs s) = do_eval_res vs s := by
  unfold do_eval_res
  dsimp only
  repeat' split
  all_goals simp [fix_clock]

/- HOL4: fix_clock (s1:'ffi state) (evaluate s1 env e) = evaluate s1 env e /\
   fix_clock s1 (evaluate_decs s1 env ds) = evaluate_decs s1 env ds -/
theorem fix_clock_evaluate {φ : Type} [Nonempty φ]
    (s1 : state φ) (env : sem_env v) (e : List exp) (ds : List dec) :
    fix_clock s1 (evaluate s1 env e) = evaluate s1 env e ∧
      fix_clock s1 (evaluate_decs s1 env ds) = evaluate_decs s1 env ds := by
  constructor
  · generalize h : evaluate s1 env e = z
    obtain ⟨s,r⟩ := z
    simp [fix_clock,(evaluate_clock.1 _ _ _ _ _ h)]
  · generalize h : evaluate_decs s1 env ds = z
    obtain ⟨s,r⟩ := z
    simp [fix_clock,(evaluate_clock.2.2 _ _ _ _ _ h)]

/- HOL4: (∀st env. evaluate st env [] = (st,Rval [])) ∧
  (∀st es env e2 e1.
     evaluate st env (e1::e2::es) =
     case evaluate st env [e1] of
       (st',Rval v1) =>
         (case evaluate st' env (e2::es) of
            (st'',Rval vs) => (st'',Rval (HD v1::vs))
          | (st'',Rerr v8) => (st'',Rerr v8))
     | (st',Rerr v10) => (st',Rerr v10)) ∧ (∀st l env. evaluate st env [Lit l] = (st,Rval [Litv l])) ∧
  (∀st env e.
     evaluate st env [Raise e] =
     case evaluate st env [e] of (st',Rval v) => (st',Rerr (Rraise (HD v))) | (st',Rerr v8) => (st',Rerr v8)) ∧
  (∀st pes env e.
     evaluate st env [Handle e pes] =
     case evaluate st env [e] of
       (st',Rval v7) => (st',Rval v7)
     | (st',Rerr (Rraise v)) =>
       if can_pmatch_all env.c st'.refs (MAP FST pes) v then evaluate_match st' env v pes v
       else (st',Rerr (Rabort Rtype_error))
     | (st',Rerr (Rabort v12)) => (st',Rerr (Rabort v12))) ∧
  (∀st es env cn.
     evaluate st env [Con cn es] =
     if do_con_check env.c cn (LENGTH es) then
       case evaluate st env (REVERSE es) of
         (st',Rval vs) =>
           (case build_conv env.c cn (REVERSE vs) of NONE => (st',Rerr (Rabort Rtype_error)) | SOME v => (st',Rval [v]))
       | (st',Rerr v8) => (st',Rerr v8)
     else (st,Rerr (Rabort Rtype_error))) ∧
  (∀st n env.
     evaluate st env [Var n] = case nsLookup env.v n of NONE => (st,Rerr (Rabort Rtype_error)) | SOME v => (st,Rval [v])) ∧
  (∀x st env e. evaluate st env [Fun x e] = (st,Rval [Closure env x e])) ∧
  (∀st op es env.
     evaluate st env [App op es] =
     case evaluate st env (REVERSE es) of
       (st',Rval vs) =>
         if op = Opapp then
           case do_opapp (REVERSE vs) of
             NONE => (st',Rerr (Rabort Rtype_error))
           | SOME (env',e) =>
             if st'.clock = 0 then (st',Rerr (Rabort Rtimeout_error)) else evaluate (dec_clock st') env' [e]
         else if op = ThunkOp ForceThunk then
           case dest_thunk (REVERSE vs) st'.refs of
             BadRef => (st',Rerr (Rabort Rtype_error))
           | NotThunk => (st',Rerr (Rabort Rtype_error))
           | IsThunk Evaluated v => (st',Rval [v])
           | IsThunk NotEvaluated v =>
             case do_opapp [v; Conv NONE []] of
               NONE => (st',Rerr (Rabort Rtype_error))
             | SOME (env',e) =>
               if st'.clock = 0 then (st',Rerr (Rabort Rtimeout_error))
               else
                 case evaluate (dec_clock st') env' [e] of
                   (st2,Rval vs2) =>
                     (case update_thunk (REVERSE vs) st2.refs vs2 of
                        NONE => (st2,Rerr (Rabort Rtype_error))
                      | SOME refs => (st2 with refs := refs,Rval vs2))
                 | (st2,Rerr e) => (st2,Rerr e)
         else if op = Eval then
           case do_eval_init (REVERSE vs) st'.eval_state (:'ffi) of
             NONE =>
               (case do_eval_fail (REVERSE vs) st'.eval_state of
                  NONE =>
                    (case do_eval_res (REVERSE vs) st' of
                       (st1,Rval (env1,decs)) =>
                         if st1.clock = 0 then (st1,Rerr (Rabort Rtimeout_error))
                         else
                           (case evaluate_decs (dec_clock st1) env1 decs of
                              (st2,Rval env2) =>
                                (case declare_env st2.eval_state (env2 +++ env1) of
                                   NONE => (st2,Rerr (Rabort Rtype_error))
                                 | SOME (x,es2) =>
                                   (st2 with eval_state := reset_env_generation st'.eval_state es2,
                                    Rval [eval_result st'.eval_state x]))
                            | (st2,Rerr (Rraise v7)) =>
                              (st2 with eval_state := reset_env_generation st'.eval_state st2.eval_state,
                               Rerr (Rraise v7))
                            | (st2,Rerr (Rabort a)) => (st2,Rerr (Rabort a)))
                     | (st1,Rerr e) => (st1,Rerr e))
                | SOME v =>
                  (st' with
                   ptr_eq_oracle := eval_fail_ptr_eq (REVERSE vs) st'.eval_state st'.refs st'.ptr_eq_oracle (:'ffi),
                   Rval [v]))
           | SOME es' => (st' with eval_state := SOME es',Rval [Conv NONE []])
         else if op = PtrEq then
           case REVERSE vs of
             [] => (st',Rerr (Rabort Rtype_error))
           | [v1] => (st',Rerr (Rabort Rtype_error))
           | [v1; v2] =>
             (case do_eq v1 v2 of
                Eq_val b =>
                  (st' with ptr_eq_oracle := st'.ptr_eq_oracle⦇0 ↦ shift_seq 1 (st'.ptr_eq_oracle 0)⦈,
                   Rval [Boolv (b ∧ st'.ptr_eq_oracle 0 0)])
              | Eq_type_error => (st',Rerr (Rabort Rtype_error)))
           | v1::v2::v12::v13 => (st',Rerr (Rabort Rtype_error))
         else
           (case do_app (st'.refs,st'.ffi) op (REVERSE vs) of
              NONE => (st',Rerr (Rabort Rtype_error))
            | SOME ((refs,ffi),r) => (st' with <|refs := refs; ffi := ffi|>,list_result r))
     | (st',Rerr v17) => (st',Rerr v17)) ∧
  (∀st lop env e2 e1.
     evaluate st env [Log lop e1 e2] =
     case evaluate st env [e1] of
       (st',Rval v1) =>
         (case do_log lop (HD v1) e2 of
            NONE => (st',Rerr (Rabort Rtype_error))
          | SOME (Exp e) => evaluate st' env [e]
          | SOME (Val v) => (st',Rval [v]))
     | (st',Rerr v9) => (st',Rerr v9)) ∧
  (∀st env e3 e2 e1.
     evaluate st env [If e1 e2 e3] =
     case evaluate st env [e1] of
       (st',Rval v) =>
         (case do_if (HD v) e2 e3 of NONE => (st',Rerr (Rabort Rtype_error)) | SOME e => evaluate st' env [e])
     | (st',Rerr v8) => (st',Rerr v8)) ∧
  (∀st pes env e.
     evaluate st env [Mat e pes] =
     case evaluate st env [e] of
       (st',Rval v) =>
         if can_pmatch_all env.c st'.refs (MAP FST pes) (HD v) then evaluate_match st' env (HD v) pes bind_exn_v
         else (st',Rerr (Rabort Rtype_error))
     | (st',Rerr v8) => (st',Rerr v8)) ∧
  (∀xo st env e2 e1.
     evaluate st env [Let xo e1 e2] =
     case evaluate st env [e1] of
       (st',Rval v) => evaluate st' (env with v := nsOptBind xo (HD v) env.v) [e2]
     | (st',Rerr v8) => (st',Rerr v8)) ∧
  (∀st funs env e.
     evaluate st env [Letrec funs e] =
     if ALL_DISTINCT (MAP (λ(x,y,z). x) funs) then evaluate st (env with v := build_rec_env funs env env.v) [e]
     else (st,Rerr (Rabort Rtype_error))) ∧ (∀t st env e. evaluate st env [Tannot e t] = evaluate st env [e]) ∧
  (∀st l env e. evaluate st env [Lannot e l] = evaluate st env [e]) ∧
  (∀st path env e.
     evaluate st env [Open path e] =
     case open_dec_env path env of
       NONE => (st,Rerr (Rabort Rtype_error))
     | SOME opened => evaluate st (opened +++ env) [e]) ∧
  (∀st sa env e.
     evaluate st env [Assert e sa] =
     case evaluate st env [e] of
       (st',Rval v) => if check_shape env.c sa (HD v) then (st',Rval v) else (st',Rerr (Rabort Rtype_error))
     | (st',Rerr err) => (st',Rerr err)) ∧
  (∀v st err_v env. evaluate_match st env v [] err_v = (st,Rerr (Rraise err_v))) ∧
  (∀v st pes p err_v env e.
     evaluate_match st env v ((p,e)::pes) err_v =
     if ALL_DISTINCT (pat_bindings p) then
       case pmatch env.c st.refs p v [] of
         No_match => evaluate_match st env v pes err_v
       | Match_type_error => (st,Rerr (Rabort Rtype_error))
       | Match env_v' => evaluate st (env with v := nsAppend (alist_to_ns env_v') env.v) [e]
     else (st,Rerr (Rabort Rtype_error))) ∧
  (∀st env. evaluate_decs st env [] = (st,Rval <|v := nsEmpty; c := nsEmpty|>)) ∧
  (∀st env ds d2 d1.
     evaluate_decs st env (d1::d2::ds) =
     case evaluate_decs st env [d1] of
       (st1,Rval env1) => (case evaluate_decs st1 (env1 +++ env) (d2::ds) of (st2,r) => (st2,combine_dec_result env1 r))
     | (st1,Rerr v7) => (st1,Rerr v7)) ∧
  (∀st p locs env e.
     evaluate_decs st env [Dlet locs p e] =
     if ALL_DISTINCT (pat_bindings p) ∧ check_exp_constructors env.c e then
       case evaluate st env [e] of
         (st',Rval v) =>
           (st',
            case pmatch env.c st'.refs p (HD v) [] of
              No_match => Rerr (Rraise bind_exn_v)
            | Match_type_error => Rerr (Rabort Rtype_error)
            | Match new_vals => Rval <|v := alist_to_ns new_vals; c := nsEmpty|>)
       | (st',Rerr err) => (st',Rerr err)
     else (st,Rerr (Rabort Rtype_error))) ∧
  (∀st locs funs env.
     evaluate_decs st env [Dletrec locs funs] =
     (st,
      if ALL_DISTINCT (MAP (λ(x,y,z). x) funs) ∧ EVERY (λ(f,n,e). check_exp_constructors env.c e) funs then
        Rval <|v := build_rec_env funs env nsEmpty; c := nsEmpty|>
      else Rerr (Rabort Rtype_error))) ∧
  (∀tds st locs env.
     evaluate_decs st env [Dtype locs tds] =
     if EVERY check_dup_ctors tds then
       (st with next_type_stamp := st.next_type_stamp + LENGTH tds,
        Rval <|v := nsEmpty; c := build_tdefs st.next_type_stamp tds|>)
     else (st,Rerr (Rabort Rtype_error))) ∧
  (∀tvs tn t st locs env. evaluate_decs st env [Dtabbrev locs tvs tn t] = (st,Rval <|v := nsEmpty; c := nsEmpty|>)) ∧
  (∀st n env.
     evaluate_decs st env [Denv n] =
     case declare_env st.eval_state env of
       NONE => (st,Rerr (Rabort Rtype_error))
     | SOME (x,es') => (st with eval_state := es',Rval <|v := nsSing n x; c := nsEmpty|>)) ∧
  (∀ts st locs env cn.
     evaluate_decs st env [Dexn locs cn ts] =
     (st with next_exn_stamp := st.next_exn_stamp + 1,
      Rval <|v := nsEmpty; c := nsSing cn (LENGTH ts,ExnStamp st.next_exn_stamp)|>)) ∧
  (∀st path locs env.
     evaluate_decs st env [Dopen locs path] =
     case open_dec_env path env of NONE => (st,Rerr (Rabort Rtype_error)) | SOME opened => (st,Rval opened)) ∧
  (∀st mn env ds.
     evaluate_decs st env [Dmod mn ds] =
     case evaluate_decs st env ds of
       (st',r) =>
         (st',case r of Rval env' => Rval <|v := nsLift mn env'.v; c := nsLift mn env'.c|> | Rerr err => Rerr err)) ∧
  ∀st lds env ds.
    evaluate_decs st env [Dlocal lds ds] =
    case evaluate_decs st env lds of
      (st1,Rval env1) => evaluate_decs st1 (env1 +++ env) ds
    | (st1,Rerr v7) => (st1,Rerr v7) -/
theorem full_evaluate_def {φ : Type} [Nonempty φ] :
    (∀ (st : state φ) (env : sem_env v), evaluate st env [] = (st,Rval [])) ∧
      (∀ (st : state φ) es (env : sem_env v) e2 e1,
         evaluate st env (e1::e2::es) =
         match evaluate st env [e1] with
         | (st',Rval v1) =>
             (match evaluate st' env (e2::es) with
              | (st'',Rval vs) => (st'',Rval (HD v1::vs))
              | (st'',Rerr v8) => (st'',Rerr v8))
         | (st',Rerr v10) => (st',Rerr v10)) ∧ (∀ (st : state φ) l (env : sem_env v), evaluate st env [Lit l] = (st,Rval [Litv l])) ∧
      (∀ (st : state φ) (env : sem_env v) e,
         evaluate st env [Raise e] =
         match evaluate st env [e] with | (st',Rval v) => (st',Rerr (Rraise (HD v))) | (st',Rerr v8) => (st',Rerr v8)) ∧
      (∀ (st : state φ) pes (env : sem_env v) e,
         evaluate st env [Handle e pes] =
         match evaluate st env [e] with
         | (st',Rval v7) => (st',Rval v7)
         | (st',Rerr (Rraise v)) =>
           if can_pmatch_all env.c st'.refs (MAP Prod.fst pes) v then evaluate_match st' env v pes v
           else (st',Rerr (Rabort Rtype_error))
         | (st',Rerr (Rabort v12)) => (st',Rerr (Rabort v12))) ∧
      (∀ (st : state φ) es (env : sem_env v) cn,
         evaluate st env [Con cn es] =
         if do_con_check env.c cn (LENGTH es) then
           match evaluate st env (REVERSE es) with
           | (st',Rval vs) =>
               (match build_conv env.c cn (REVERSE vs) with | none => (st',Rerr (Rabort Rtype_error)) | some v => (st',Rval [v]))
           | (st',Rerr v8) => (st',Rerr v8)
         else (st,Rerr (Rabort Rtype_error))) ∧
      (∀ (st : state φ) n (env : sem_env v),
         evaluate st env [Ident n] = match nsLookup env.v n with | none => (st,Rerr (Rabort Rtype_error)) | some v => (st,Rval [v])) ∧
      (∀ x (st : state φ) (env : sem_env v) e, evaluate st env [Fun x e] = (st,Rval [Closure env x e])) ∧
      (∀ (st : state φ) op es (env : sem_env v),
         evaluate st env [App op es] =
         match evaluate st env (REVERSE es) with
         | (st',Rval vs) =>
             if op = Opapp then
               match do_opapp (REVERSE vs) with
               | none => (st',Rerr (Rabort Rtype_error))
               | some (env',e) =>
                 if st'.clock = 0 then (st',Rerr (Rabort Rtimeout_error)) else evaluate (dec_clock st') env' [e]
             else if op = ThunkOp ForceThunk then
               match dest_thunk (REVERSE vs) st'.refs with
               | BadRef => (st',Rerr (Rabort Rtype_error))
               | NotThunk => (st',Rerr (Rabort Rtype_error))
               | IsThunk Evaluated v => (st',Rval [v])
               | IsThunk NotEvaluated v =>
                 match do_opapp [v, Conv none []] with
                 | none => (st',Rerr (Rabort Rtype_error))
                 | some (env',e) =>
                   if st'.clock = 0 then (st',Rerr (Rabort Rtimeout_error))
                   else
                     match evaluate (dec_clock st') env' [e] with
                     | (st2,Rval vs2) =>
                         (match update_thunk (REVERSE vs) st2.refs vs2 with
                          | none => (st2,Rerr (Rabort Rtype_error))
                          | some refs => ({st2 with refs := refs},Rval vs2))
                     | (st2,Rerr e) => (st2,Rerr e)
             else if op = Eval then
               match do_eval_init (REVERSE vs) st'.eval_state (itself.the_value : itself φ) with
               | none =>
                   (match do_eval_fail (REVERSE vs) st'.eval_state with
                    | none =>
                        (match do_eval_res (REVERSE vs) st' with
                         | (st1,Rval (env1,decs)) =>
                             if st1.clock = 0 then (st1,Rerr (Rabort Rtimeout_error))
                             else
                               (match evaluate_decs (dec_clock st1) env1 decs with
                                | (st2,Rval env2) =>
                                    (match declare_env st2.eval_state (extend_dec_env env2 env1) with
                                     | none => (st2,Rerr (Rabort Rtype_error))
                                     | some (x,es2) =>
                                       ({st2 with eval_state := reset_env_generation st'.eval_state es2},
                                        Rval [eval_result st'.eval_state x]))
                                | (st2,Rerr (Rraise v7)) =>
                                  ({st2 with eval_state := reset_env_generation st'.eval_state st2.eval_state},
                                   Rerr (Rraise v7))
                                | (st2,Rerr (Rabort a)) => (st2,Rerr (Rabort a)))
                         | (st1,Rerr e) => (st1,Rerr e))
                    | some v =>
                      ({st' with
                       ptr_eq_oracle := eval_fail_ptr_eq (REVERSE vs) st'.eval_state st'.refs st'.ptr_eq_oracle (itself.the_value : itself φ)},
                       Rval [v]))
               | some es' => ({st' with eval_state := some es'},Rval [Conv none []])
             else if op = PtrEq then
               match REVERSE vs with
               | [] => (st',Rerr (Rabort Rtype_error))
               | [v1] => (st',Rerr (Rabort Rtype_error))
               | [v1, v2] =>
                 (match do_eq v1 v2 with
                  | Eq_val b =>
                      ({st' with ptr_eq_oracle := UPDATE 0 (shift_seq 1 (st'.ptr_eq_oracle 0)) st'.ptr_eq_oracle},
                       Rval [Boolv (b ∧ st'.ptr_eq_oracle 0 0)])
                  | Eq_type_error => (st',Rerr (Rabort Rtype_error)))
               | v1::v2::v12::v13 => (st',Rerr (Rabort Rtype_error))
             else
               (match do_app (st'.refs,st'.ffi) op (REVERSE vs) with
                | none => (st',Rerr (Rabort Rtype_error))
                | some ((refs,ffi),r) => ({st' with refs := refs, ffi := ffi},list_result r))
         | (st',Rerr v17) => (st',Rerr v17)) ∧
      (∀ (st : state φ) lop (env : sem_env v) e2 e1,
         evaluate st env [Log lop e1 e2] =
         match evaluate st env [e1] with
         | (st',Rval v1) =>
             (match do_log lop (HD v1) e2 with
              | none => (st',Rerr (Rabort Rtype_error))
              | some (Exp e) => evaluate st' env [e]
              | some (Val v) => (st',Rval [v]))
         | (st',Rerr v9) => (st',Rerr v9)) ∧
      (∀ (st : state φ) (env : sem_env v) e3 e2 e1,
         evaluate st env [If e1 e2 e3] =
         match evaluate st env [e1] with
         | (st',Rval v) =>
             (match do_if (HD v) e2 e3 with | none => (st',Rerr (Rabort Rtype_error)) | some e => evaluate st' env [e])
         | (st',Rerr v8) => (st',Rerr v8)) ∧
      (∀ (st : state φ) pes (env : sem_env v) e,
         evaluate st env [Mat e pes] =
         match evaluate st env [e] with
         | (st',Rval v) =>
             if can_pmatch_all env.c st'.refs (MAP Prod.fst pes) (HD v) then evaluate_match st' env (HD v) pes bind_exn_v
             else (st',Rerr (Rabort Rtype_error))
         | (st',Rerr v8) => (st',Rerr v8)) ∧
      (∀ xo (st : state φ) (env : sem_env v) e2 e1,
         evaluate st env [Let xo e1 e2] =
         match evaluate st env [e1] with
         | (st',Rval v) => evaluate st' {env with v := nsOptBind xo (HD v) env.v} [e2]
         | (st',Rerr v8) => (st',Rerr v8)) ∧
      (∀ (st : state φ) funs (env : sem_env v) e,
         evaluate st env [Letrec funs e] =
         if ALL_DISTINCT (MAP (fun (x,_,_) => x) funs) then evaluate st {env with v := build_rec_env funs env env.v} [e]
         else (st,Rerr (Rabort Rtype_error))) ∧ (∀ t (st : state φ) (env : sem_env v) e, evaluate st env [Tannot e t] = evaluate st env [e]) ∧
      (∀ (st : state φ) l (env : sem_env v) e, evaluate st env [Lannot e l] = evaluate st env [e]) ∧
      (∀ (st : state φ) path (env : sem_env v) e,
         evaluate st env [Open path e] =
         match open_dec_env path env with
         | none => (st,Rerr (Rabort Rtype_error))
         | some opened => evaluate st (extend_dec_env opened env) [e]) ∧
      (∀ (st : state φ) sa (env : sem_env v) e,
         evaluate st env [Assert e sa] =
         match evaluate st env [e] with
         | (st',Rval v) => if check_shape env.c sa (HD v) then (st',Rval v) else (st',Rerr (Rabort Rtype_error))
         | (st',Rerr err) => (st',Rerr err)) ∧
      (∀ v (st : state φ) err_v (env : sem_env semanticPrimitives.v), evaluate_match st env v [] err_v = (st,Rerr (Rraise err_v))) ∧
      (∀ v (st : state φ) pes p err_v (env : sem_env semanticPrimitives.v) e,
         evaluate_match st env v ((p,e)::pes) err_v =
         if ALL_DISTINCT (pat_bindings p) then
           match pmatch env.c st.refs p v [] with
           | No_match => evaluate_match st env v pes err_v
           | Match_type_error => (st,Rerr (Rabort Rtype_error))
           | Match env_v' => evaluate st {env with v := nsAppend (alist_to_ns env_v') env.v} [e]
         else (st,Rerr (Rabort Rtype_error))) ∧
      (∀ (st : state φ) (env : sem_env v), evaluate_decs st env [] = (st,Rval { v := nsEmpty, c := nsEmpty })) ∧
      (∀ (st : state φ) (env : sem_env v) ds d2 d1,
         evaluate_decs st env (d1::d2::ds) =
         match evaluate_decs st env [d1] with
         | (st1,Rval env1) => (match evaluate_decs st1 (extend_dec_env env1 env) (d2::ds) with | (st2,r) => (st2,combine_dec_result env1 r))
         | (st1,Rerr v7) => (st1,Rerr v7)) ∧
      (∀ (st : state φ) p locs (env : sem_env v) e,
         evaluate_decs st env [Dlet locs p e] =
         if ALL_DISTINCT (pat_bindings p) ∧ check_exp_constructors env.c e then
           match evaluate st env [e] with
           | (st',Rval v) =>
               (st',
                match pmatch env.c st'.refs p (HD v) [] with
                | No_match => Rerr (Rraise bind_exn_v)
                | Match_type_error => Rerr (Rabort Rtype_error)
                | Match new_vals => Rval { v := alist_to_ns new_vals, c := nsEmpty })
           | (st',Rerr err) => (st',Rerr err)
         else (st,Rerr (Rabort Rtype_error))) ∧
      (∀ (st : state φ) locs funs (env : sem_env v),
         evaluate_decs st env [Dletrec locs funs] =
         (st,
          if ALL_DISTINCT (MAP (fun (x,_,_) => x) funs) ∧ EVERY (fun (_,_,e) => check_exp_constructors env.c e) funs then
            Rval { v := build_rec_env funs env nsEmpty, c := nsEmpty }
          else Rerr (Rabort Rtype_error))) ∧
      (∀ tds (st : state φ) locs (env : sem_env v),
         evaluate_decs st env [Dtype locs tds] =
         if EVERY check_dup_ctors tds then
           ({st with next_type_stamp := st.next_type_stamp + LENGTH tds},
            Rval { v := nsEmpty, c := build_tdefs st.next_type_stamp tds })
         else (st,Rerr (Rabort Rtype_error))) ∧
      (∀ tvs tn t (st : state φ) locs (env : sem_env v), evaluate_decs st env [Dtabbrev locs tvs tn t] = (st,Rval { v := nsEmpty, c := nsEmpty })) ∧
      (∀ (st : state φ) n (env : sem_env v),
         evaluate_decs st env [Denv n] =
         match declare_env st.eval_state env with
         | none => (st,Rerr (Rabort Rtype_error))
         | some (x,es') => ({st with eval_state := es'},Rval { v := nsSing n x, c := nsEmpty })) ∧
      (∀ ts (st : state φ) locs (env : sem_env v) cn,
         evaluate_decs st env [Dexn locs cn ts] =
         ({st with next_exn_stamp := st.next_exn_stamp + 1},
          Rval { v := nsEmpty, c := nsSing cn (LENGTH ts,ExnStamp st.next_exn_stamp) })) ∧
      (∀ (st : state φ) path locs (env : sem_env v),
         evaluate_decs st env [Dopen locs path] =
         match open_dec_env path env with | none => (st,Rerr (Rabort Rtype_error)) | some opened => (st,Rval opened)) ∧
      (∀ (st : state φ) mn (env : sem_env v) ds,
         evaluate_decs st env [Dmod mn ds] =
         match evaluate_decs st env ds with
         | (st',r) =>
             (st',match r with | Rval env' => Rval { v := nsLift mn env'.v, c := nsLift mn env'.c } | Rerr err => Rerr err)) ∧
      ∀ (st : state φ) lds (env : sem_env v) ds,
        evaluate_decs st env [Dlocal lds ds] =
        match evaluate_decs st env lds with
        | (st1,Rval env1) => evaluate_decs st1 (extend_dec_env env1 env) ds
        | (st1,Rerr v7) => (st1,Rerr v7) := by
  refine ⟨fun st env => by rw [evaluate], ?econs, fun st l env => by rw [evaluate], ?raise, ?handle,
    ?con, ?ident, fun x st env e => by rw [evaluate], ?app, ?log, ?iff, ?mat,
    ?lett, ?letrec, fun t st env e => by rw [evaluate], fun st l env e => by rw [evaluate], ?opn, ?assert,
    fun x st err_v env => by rw [evaluate_match], ?mcons, fun st env => by rw [evaluate_decs], ?dcons,
    ?dlet, ?dletrec, ?dtype, ?dtabbrev, ?denv, ?dexn, ?dopen, ?dmod, ?dlocal⟩
  case econs =>
    intro st es env e2 e1
    rw [evaluate]
    split
    · rename_i h; rw [_root_.Aux.M8PartD.fix_clock_eval] at h; simp only [h]
    · rename_i h; rw [_root_.Aux.M8PartD.fix_clock_eval] at h; simp only [h]
  case raise => intro st env e; rw [evaluate]
  case ident => intro st n env; rw [evaluate]
  case handle =>
    intro st pes env e
    rw [evaluate]
    split
    · rename_i h; rw [_root_.Aux.M8PartD.fix_clock_eval] at h; simp only [h]
    · rename_i h; rw [_root_.Aux.M8PartD.fix_clock_eval] at h; simp only [h]
    · rename_i h; rw [_root_.Aux.M8PartD.fix_clock_eval] at h; simp only [h]
  case con => intro st es env cn; rw [evaluate]
  case app =>
    intro st o es env
    rw [evaluate]
    split
    · rename_i st' vs h; rw [_root_.Aux.M8PartD.fix_clock_eval] at h; simp only [h]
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
            generalize do_eval_init (REVERSE vs) st'.eval_state _ = oo
            rcases oo with _ | es'
            · simp only
              generalize do_eval_fail (REVERSE vs) st'.eval_state = ff
              rcases ff with _ | x
              · simp only
                split
                · rename_i h4; rw [_root_.Aux.M8PartD.fix_clock_do_eval_res'] at h4; simp only [h4]
                  split
                  · rfl
                  · simp only [_root_.Aux.M8PartD.fix_clock_eval_decs]
                    generalize evaluate_decs (dec_clock _) _ _ = r
                    rcases r with ⟨st2, env2 | (_ | _)⟩
                    · dsimp only
                      generalize declare_env _ _ = oo
                      rcases oo with _ | ⟨x, es2⟩ <;> rfl
                    · rfl
                    · rfl
                · rename_i h4; rw [_root_.Aux.M8PartD.fix_clock_do_eval_res'] at h4; simp only [h4]
              · rfl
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
      rw [_root_.Aux.M8PartD.fix_clock_eval] at hne ⊢
      generalize evaluate st env (REVERSE es) = r at hne ⊢
      rcases r with ⟨st', vs | e⟩
      · exact absurd rfl (hne st' vs)
      · rfl
  case log =>
    intro st lop env e2 e1
    rw [evaluate]
    split
    · rename_i h; rw [_root_.Aux.M8PartD.fix_clock_eval] at h; simp only [h]
      split
      · rename_i h; simp only [h]
      · rename_i h; simp only [h]
      · rename_i h; simp only [h]
    · rename_i h; rw [_root_.Aux.M8PartD.fix_clock_eval] at h; simp only [h]
  case iff =>
    intro st env e3 e2 e1
    rw [evaluate]
    split
    · rename_i h; rw [_root_.Aux.M8PartD.fix_clock_eval] at h; simp only [h]
      split
      · rename_i h; simp only [h]
      · rename_i h; simp only [h]
    · rename_i h; rw [_root_.Aux.M8PartD.fix_clock_eval] at h; simp only [h]
  case mat =>
    intro st pes env e
    rw [evaluate]
    split
    · rename_i h; rw [_root_.Aux.M8PartD.fix_clock_eval] at h; simp only [h]
    · rename_i h; rw [_root_.Aux.M8PartD.fix_clock_eval] at h; simp only [h]
  case lett =>
    intro xo st env e2 e1
    rw [evaluate]
    split
    · rename_i h; rw [_root_.Aux.M8PartD.fix_clock_eval] at h; simp only [h]
    · rename_i h; rw [_root_.Aux.M8PartD.fix_clock_eval] at h; simp only [h]
  case letrec => intro st funs env e; rw [evaluate]
  case opn => intro st path env e; rw [evaluate]
  case assert => intro st sa env e; rw [evaluate]
  case mcons => intro x st pes p err_v env e; rw [evaluate_match]
  case dcons =>
    intro st env ds d2 d1
    rw [evaluate_decs]
    split
    · rename_i h; rw [_root_.Aux.M8PartD.fix_clock_eval_decs] at h; simp only [h]
    · rename_i h; rw [_root_.Aux.M8PartD.fix_clock_eval_decs] at h; simp only [h]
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
    · rename_i h; rw [_root_.Aux.M8PartD.fix_clock_eval_decs] at h; simp only [h]
    · rename_i h; rw [_root_.Aux.M8PartD.fix_clock_eval_decs] at h; simp only [h]

/- HOL4: ∀P0 P1 P2.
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
       (∀st' v11 vs st1 v3 v5 env1 decs.
          evaluate st env (REVERSE es) = (st',v11) ∧ v11 = Rval vs ∧ op ≠ Opapp ∧ op ≠ ThunkOp ForceThunk ∧ op = Eval ∧
          do_eval_init (REVERSE vs) st'.eval_state (:'ffi) = NONE ∧ do_eval_fail (REVERSE vs) st'.eval_state = NONE ∧
          do_eval_res (REVERSE vs) st' = (st1,v3) ∧ v3 = Rval v5 ∧ v5 = (env1,decs) ∧ st1.clock ≠ 0 ⇒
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
    (∀v0 v1 v2. P0 v0 v1 v2) ∧ (∀v0 v1 v2 v3 v4. P1 v0 v1 v2 v3 v4) ∧ ∀v0 v1 v2. P2 v0 v1 v2 -/
theorem full_evaluate_ind {φ : Type} [Nonempty φ] :
    ∀ (P0 : state φ → sem_env v → List exp → Prop)
          (P1 : state φ → sem_env v → v → List (pat × exp) → v → Prop)
          (P2 : state φ → sem_env v → List dec → Prop),
        (∀ (st : state φ) (env : sem_env v), P0 st env []) ∧
        (∀ (st : state φ) (env : sem_env v) e1 e2 es,
           (∀ st' v3 v1, evaluate st env [e1] = (st',v3) ∧ v3 = Rval v1 → P0 st' env (e2::es)) ∧ P0 st env [e1] →
           P0 st env (e1::e2::es)) ∧ (∀ (st : state φ) (env : sem_env v) l, P0 st env [Lit l]) ∧ (∀ (st : state φ) (env : sem_env v) e, P0 st env [e] → P0 st env [Raise e]) ∧
        (∀ (st : state φ) (env : sem_env v) e pes,
           (∀ st' v2 v4 v,
              evaluate st env [e] = (st',v2) ∧ v2 = Rerr v4 ∧ v4 = Rraise v ∧ can_pmatch_all env.c st'.refs (MAP Prod.fst pes) v →
              P1 st' env v pes v) ∧ P0 st env [e] →
           P0 st env [Handle e pes]) ∧
        (∀ (st : state φ) (env : sem_env v) cn es, (do_con_check env.c cn (LENGTH es) → P0 st env (REVERSE es)) → P0 st env [Con cn es]) ∧
        (∀ (st : state φ) (env : sem_env v) n, P0 st env [Ident n]) ∧ (∀ (st : state φ) (env : sem_env v) x e, P0 st env [Fun x e]) ∧
        (∀ (st : state φ) (env : sem_env v) op es,
           (∀ st' v11 vs v env' e,
              evaluate st env (REVERSE es) = (st',v11) ∧ v11 = Rval vs ∧ op = Opapp ∧ do_opapp (REVERSE vs) = some v ∧
              v = (env',e) ∧ st'.clock ≠ 0 →
              P0 (dec_clock st') env' [e]) ∧
           (∀ st' v11 vs st1 v3 v5 env1 decs,
              evaluate st env (REVERSE es) = (st',v11) ∧ v11 = Rval vs ∧ op ≠ Opapp ∧ op ≠ ThunkOp ForceThunk ∧ op = Eval ∧
              do_eval_init (REVERSE vs) st'.eval_state (itself.the_value : itself φ) = none ∧ do_eval_fail (REVERSE vs) st'.eval_state = none ∧
              do_eval_res (REVERSE vs) st' = (st1,v3) ∧ v3 = Rval v5 ∧ v5 = (env1,decs) ∧ st1.clock ≠ 0 →
              P2 (dec_clock st1) env1 decs) ∧
           (∀ st' v11 vs v2 v v' env' e,
              evaluate st env (REVERSE es) = (st',v11) ∧ v11 = Rval vs ∧ op ≠ Opapp ∧ op = ThunkOp ForceThunk ∧
              dest_thunk (REVERSE vs) st'.refs = IsThunk v2 v ∧ v2 = NotEvaluated ∧ do_opapp [v, Conv none []] = some v' ∧
              v' = (env',e) ∧ st'.clock ≠ 0 →
              P0 (dec_clock st') env' [e]) ∧ P0 st env (REVERSE es) →
           P0 st env [App op es]) ∧
        (∀ (st : state φ) (env : sem_env v) lop e1 e2,
           (∀ st' v3 v1 v1' e,
              evaluate st env [e1] = (st',v3) ∧ v3 = Rval v1 ∧ do_log lop (HD v1) e2 = some v1' ∧ v1' = Exp e →
              P0 st' env [e]) ∧ P0 st env [e1] →
           P0 st env [Log lop e1 e2]) ∧
        (∀ (st : state φ) (env : sem_env v) e1 e2 e3,
           (∀ st' v2 v e, evaluate st env [e1] = (st',v2) ∧ v2 = Rval v ∧ do_if (HD v) e2 e3 = some e → P0 st' env [e]) ∧
           P0 st env [e1] →
           P0 st env [If e1 e2 e3]) ∧
        (∀ (st : state φ) (env : sem_env v) e pes,
           (∀ st' v2 v,
              evaluate st env [e] = (st',v2) ∧ v2 = Rval v ∧ can_pmatch_all env.c st'.refs (MAP Prod.fst pes) (HD v) →
              P1 st' env (HD v) pes bind_exn_v) ∧ P0 st env [e] →
           P0 st env [Mat e pes]) ∧
        (∀ (st : state φ) (env : sem_env v) xo e1 e2,
           (∀ st' v2 v, evaluate st env [e1] = (st',v2) ∧ v2 = Rval v → P0 st' {env with v := nsOptBind xo (HD v) env.v} [e2]) ∧
           P0 st env [e1] →
           P0 st env [Let xo e1 e2]) ∧
        (∀ (st : state φ) (env : sem_env v) funs e,
           (ALL_DISTINCT (MAP (fun (x,_,_) => x) funs) → P0 st {env with v := build_rec_env funs env env.v} [e]) →
           P0 st env [Letrec funs e]) ∧ (∀ (st : state φ) (env : sem_env v) e t, P0 st env [e] → P0 st env [Tannot e t]) ∧
        (∀ (st : state φ) (env : sem_env v) e l, P0 st env [e] → P0 st env [Lannot e l]) ∧
        (∀ (st : state φ) (env : sem_env v) path e,
           (∀ opened, open_dec_env path env = some opened → P0 st (extend_dec_env opened env) [e]) → P0 st env [Open path e]) ∧
        (∀ (st : state φ) (env : sem_env v) e sa, P0 st env [e] → P0 st env [Assert e sa]) ∧ (∀ (st : state φ) (env : sem_env v) v err_v, P1 st env v [] err_v) ∧
        (∀ (st : state φ) (env : sem_env v) v p e pes err_v,
           (∀ env_v',
              ALL_DISTINCT (pat_bindings p) ∧ pmatch env.c st.refs p v [] = Match env_v' →
              P0 st {env with v := nsAppend (alist_to_ns env_v') env.v} [e]) ∧
           (ALL_DISTINCT (pat_bindings p) ∧ pmatch env.c st.refs p v [] = No_match → P1 st env v pes err_v) →
           P1 st env v ((p,e)::pes) err_v) ∧ (∀ (st : state φ) (env : sem_env v), P2 st env []) ∧
        (∀ (st : state φ) (env : sem_env v) d1 d2 ds,
           (∀ st1 v1 env1, evaluate_decs st env [d1] = (st1,v1) ∧ v1 = Rval env1 → P2 st1 (extend_dec_env env1 env) (d2::ds)) ∧
           P2 st env [d1] →
           P2 st env (d1::d2::ds)) ∧
        (∀ (st : state φ) (env : sem_env v) locs p e,
           (ALL_DISTINCT (pat_bindings p) ∧ check_exp_constructors env.c e → P0 st env [e]) → P2 st env [Dlet locs p e]) ∧
        (∀ (st : state φ) (env : sem_env v) locs funs, P2 st env [Dletrec locs funs]) ∧ (∀ (st : state φ) (env : sem_env v) locs tds, P2 st env [Dtype locs tds]) ∧
        (∀ (st : state φ) (env : sem_env v) locs tvs tn t, P2 st env [Dtabbrev locs tvs tn t]) ∧ (∀ (st : state φ) (env : sem_env v) n, P2 st env [Denv n]) ∧
        (∀ (st : state φ) (env : sem_env v) locs cn ts, P2 st env [Dexn locs cn ts]) ∧ (∀ (st : state φ) (env : sem_env v) locs path, P2 st env [Dopen locs path]) ∧
        (∀ (st : state φ) (env : sem_env v) mn ds, P2 st env ds → P2 st env [Dmod mn ds]) ∧
        (∀ (st : state φ) (env : sem_env v) lds ds,
           (∀ st1 v1 env1, evaluate_decs st env lds = (st1,v1) ∧ v1 = Rval env1 → P2 st1 (extend_dec_env env1 env) ds) ∧ P2 st env lds →
           P2 st env [Dlocal lds ds]) →
        (∀ v0 v1 v2, P0 v0 v1 v2) ∧ (∀ v0 v1 v2 v3 v4, P1 v0 v1 v2 v3 v4) ∧ ∀ v0 v1 v2, P2 v0 v1 v2 := by
  intro P0 P1 P2 H
  obtain ⟨hnil, hcons, hlit, hraise, hhandle, hcon, hvar, hfun, happ, hlog, hif, hmat, hlet, hletrec,
    htannot, hlannot, hopen, hassert, hmnil, hmcons, hdnil, hdcons, hdlet, hdletrec, hdtype, hdtabbrev,
    hdenv, hdexn, hdopen, hdmod, hdlocal⟩ := H
  have ec := (@evaluate_clock φ _).1
  have mc := (@evaluate_clock φ _).2.2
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
          · have := _root_.Aux.list_sizeOf_pos es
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
              (Or.inr (by simp only [REVERSE, _root_.Aux.sizeOf_reverse]; simp; omega))
          | Ident n => exact hvar st env n
          | Fun x e => exact hfun st env x e
          | App o es =>
            have hsz : sizeOf (REVERSE es) < sizeOf [App o es] := by
              simp only [REVERSE, _root_.Aux.sizeOf_reverse]; simp; omega
            apply happ
            refine ⟨?_, ?_, ?_, IH0 st env (REVERSE es) (Nat.le_refl _) (Or.inr hsz)⟩
            · intro st' v11 vs y env' e ⟨h, _, _, _, _, hc0⟩
              have := ec _ _ _ _ _ h
              exact IH0 _ env' [e] (by simp only [evalSem.Aux.dec_clock_clock]; omega)
                (Or.inl (by simp only [evalSem.Aux.dec_clock_clock]; omega))
            · intro st' v11 vs st1 v3 v5 env1 decs ⟨h, hv, _, _, _, _, _, hd, _, _, hc0⟩
              have h1 := ec _ _ _ _ _ h
              have h2 : st1.clock ≤ st'.clock := by
                have := _root_.Aux.M8PartD.fix_clock_do_eval_res' st' (REVERSE vs)
                rw [hd] at this
                exact evalSem.Aux.fix_clock_le this
              exact IH2 _ env1 decs (by simp only [evalSem.Aux.dec_clock_clock]; omega)
                (Or.inl (by simp only [evalSem.Aux.dec_clock_clock]; omega))
            · intro st' v11 vs v2 y y' env' e ⟨h, _, _, _, _, _, _, _, hc0⟩
              have := ec _ _ _ _ _ h
              exact IH0 _ env' [e] (by simp only [evalSem.Aux.dec_clock_clock]; omega)
                (Or.inl (by simp only [evalSem.Aux.dec_clock_clock]; omega))
          | Log lop e1 e2 =>
            apply hlog
            refine ⟨?_, IH0 st env [e1] (Nat.le_refl _) (Or.inr (by simp; omega))⟩
            intro st' v3 v1 v1' e ⟨h, _, hl, hv⟩
            subst hv
            have he := _root_.Aux.do_log_exp hl
            subst he
            exact IH0 st' env [e] (ec _ _ _ _ _ h) (Or.inr (by simp; omega))
          | If e1 e2 e3 =>
            apply hif
            refine ⟨?_, IH0 st env [e1] (Nat.le_refl _) (Or.inr (by simp; omega))⟩
            intro st' v2 x e ⟨h, _, hi⟩
            rcases _root_.Aux.do_if_exp hi with he | he <;> subst he <;>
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
        have hp := _root_.Aux.list_sizeOf_pos pes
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
          · have := _root_.Aux.list_sizeOf_pos ds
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

/- HOL4: (∀st env. evaluate st env [] = (st,Rval [])) ∧
  (∀st es env e2 e1.
     evaluate st env (e1::e2::es) =
     case evaluate st env [e1] of
       (st',Rval v1) =>
         (case evaluate st' env (e2::es) of
            (st'',Rval vs) => (st'',Rval (HD v1::vs))
          | (st'',Rerr v8) => (st'',Rerr v8))
     | (st',Rerr v10) => (st',Rerr v10)) ∧ (∀st l env. evaluate st env [Lit l] = (st,Rval [Litv l])) ∧
  (∀st env e.
     evaluate st env [Raise e] =
     case evaluate st env [e] of (st',Rval v) => (st',Rerr (Rraise (HD v))) | (st',Rerr v8) => (st',Rerr v8)) ∧
  (∀st pes env e.
     evaluate st env [Handle e pes] =
     case evaluate st env [e] of
       (st',Rval v7) => (st',Rval v7)
     | (st',Rerr (Rraise v)) =>
       if can_pmatch_all env.c st'.refs (MAP FST pes) v then evaluate_match st' env v pes v
       else (st',Rerr (Rabort Rtype_error))
     | (st',Rerr (Rabort v12)) => (st',Rerr (Rabort v12))) ∧
  (∀st es env cn.
     evaluate st env [Con cn es] =
     if do_con_check env.c cn (LENGTH es) then
       case evaluate st env (REVERSE es) of
         (st',Rval vs) =>
           (case build_conv env.c cn (REVERSE vs) of NONE => (st',Rerr (Rabort Rtype_error)) | SOME v => (st',Rval [v]))
       | (st',Rerr v8) => (st',Rerr v8)
     else (st,Rerr (Rabort Rtype_error))) ∧
  (∀st n env.
     evaluate st env [Var n] = case nsLookup env.v n of NONE => (st,Rerr (Rabort Rtype_error)) | SOME v => (st,Rval [v])) ∧
  (∀x st env e. evaluate st env [Fun x e] = (st,Rval [Closure env x e])) ∧
  (∀st op es env.
     evaluate st env [App op es] =
     case evaluate st env (REVERSE es) of
       (st',Rval vs) =>
         if op = Opapp then
           case do_opapp (REVERSE vs) of
             NONE => (st',Rerr (Rabort Rtype_error))
           | SOME (env',e) =>
             if st'.clock = 0 then (st',Rerr (Rabort Rtimeout_error)) else evaluate (dec_clock st') env' [e]
         else if op = ThunkOp ForceThunk then
           case dest_thunk (REVERSE vs) st'.refs of
             BadRef => (st',Rerr (Rabort Rtype_error))
           | NotThunk => (st',Rerr (Rabort Rtype_error))
           | IsThunk Evaluated v => (st',Rval [v])
           | IsThunk NotEvaluated v =>
             case do_opapp [v; Conv NONE []] of
               NONE => (st',Rerr (Rabort Rtype_error))
             | SOME (env',e) =>
               if st'.clock = 0 then (st',Rerr (Rabort Rtimeout_error))
               else
                 case evaluate (dec_clock st') env' [e] of
                   (st2,Rval vs2) =>
                     (case update_thunk (REVERSE vs) st2.refs vs2 of
                        NONE => (st2,Rerr (Rabort Rtype_error))
                      | SOME refs => (st2 with refs := refs,Rval vs2))
                 | (st2,Rerr e) => (st2,Rerr e)
         else if op = Eval then
           case do_eval_init (REVERSE vs) st'.eval_state (:'ffi) of
             NONE =>
               (case do_eval_fail (REVERSE vs) st'.eval_state of
                  NONE =>
                    (case do_eval_res (REVERSE vs) st' of
                       (st1,Rval (env1,decs)) =>
                         if st1.clock = 0 then (st1,Rerr (Rabort Rtimeout_error))
                         else
                           (case evaluate_decs (dec_clock st1) env1 decs of
                              (st2,Rval env2) =>
                                (case declare_env st2.eval_state (env2 +++ env1) of
                                   NONE => (st2,Rerr (Rabort Rtype_error))
                                 | SOME (x,es2) =>
                                   (st2 with eval_state := reset_env_generation st'.eval_state es2,
                                    Rval [eval_result st'.eval_state x]))
                            | (st2,Rerr (Rraise v7)) =>
                              (st2 with eval_state := reset_env_generation st'.eval_state st2.eval_state,
                               Rerr (Rraise v7))
                            | (st2,Rerr (Rabort a)) => (st2,Rerr (Rabort a)))
                     | (st1,Rerr e) => (st1,Rerr e))
                | SOME v =>
                  (st' with
                   ptr_eq_oracle := eval_fail_ptr_eq (REVERSE vs) st'.eval_state st'.refs st'.ptr_eq_oracle (:'ffi),
                   Rval [v]))
           | SOME es' => (st' with eval_state := SOME es',Rval [Conv NONE []])
         else if op = PtrEq then
           case REVERSE vs of
             [] => (st',Rerr (Rabort Rtype_error))
           | [v1] => (st',Rerr (Rabort Rtype_error))
           | [v1; v2] =>
             (case do_eq v1 v2 of
                Eq_val b =>
                  (st' with ptr_eq_oracle := st'.ptr_eq_oracle⦇0 ↦ shift_seq 1 (st'.ptr_eq_oracle 0)⦈,
                   Rval [Boolv (b ∧ st'.ptr_eq_oracle 0 0)])
              | Eq_type_error => (st',Rerr (Rabort Rtype_error)))
           | v1::v2::v12::v13 => (st',Rerr (Rabort Rtype_error))
         else
           (case do_app (st'.refs,st'.ffi) op (REVERSE vs) of
              NONE => (st',Rerr (Rabort Rtype_error))
            | SOME ((refs,ffi),r) => (st' with <|refs := refs; ffi := ffi|>,list_result r))
     | (st',Rerr v17) => (st',Rerr v17)) ∧
  (∀st lop env e2 e1.
     evaluate st env [Log lop e1 e2] =
     case evaluate st env [e1] of
       (st',Rval v1) =>
         (case do_log lop (HD v1) e2 of
            NONE => (st',Rerr (Rabort Rtype_error))
          | SOME (Exp e) => evaluate st' env [e]
          | SOME (Val v) => (st',Rval [v]))
     | (st',Rerr v9) => (st',Rerr v9)) ∧
  (∀st env e3 e2 e1.
     evaluate st env [If e1 e2 e3] =
     case evaluate st env [e1] of
       (st',Rval v) =>
         (case do_if (HD v) e2 e3 of NONE => (st',Rerr (Rabort Rtype_error)) | SOME e => evaluate st' env [e])
     | (st',Rerr v8) => (st',Rerr v8)) ∧
  (∀st pes env e.
     evaluate st env [Mat e pes] =
     case evaluate st env [e] of
       (st',Rval v) =>
         if can_pmatch_all env.c st'.refs (MAP FST pes) (HD v) then evaluate_match st' env (HD v) pes bind_exn_v
         else (st',Rerr (Rabort Rtype_error))
     | (st',Rerr v8) => (st',Rerr v8)) ∧
  (∀xo st env e2 e1.
     evaluate st env [Let xo e1 e2] =
     case evaluate st env [e1] of
       (st',Rval v) => evaluate st' (env with v := nsOptBind xo (HD v) env.v) [e2]
     | (st',Rerr v8) => (st',Rerr v8)) ∧
  (∀st funs env e.
     evaluate st env [Letrec funs e] =
     if ALL_DISTINCT (MAP (λ(x,y,z). x) funs) then evaluate st (env with v := build_rec_env funs env env.v) [e]
     else (st,Rerr (Rabort Rtype_error))) ∧ (∀t st env e. evaluate st env [Tannot e t] = evaluate st env [e]) ∧
  (∀st l env e. evaluate st env [Lannot e l] = evaluate st env [e]) ∧
  (∀st path env e.
     evaluate st env [Open path e] =
     case open_dec_env path env of
       NONE => (st,Rerr (Rabort Rtype_error))
     | SOME opened => evaluate st (opened +++ env) [e]) ∧
  (∀st sa env e.
     evaluate st env [Assert e sa] =
     case evaluate st env [e] of
       (st',Rval v) => if check_shape env.c sa (HD v) then (st',Rval v) else (st',Rerr (Rabort Rtype_error))
     | (st',Rerr err) => (st',Rerr err)) ∧
  (∀v st err_v env. evaluate_match st env v [] err_v = (st,Rerr (Rraise err_v))) ∧
  ∀v st pes p err_v env e.
    evaluate_match st env v ((p,e)::pes) err_v =
    if ALL_DISTINCT (pat_bindings p) then
      case pmatch env.c st.refs p v [] of
        No_match => evaluate_match st env v pes err_v
      | Match_type_error => (st,Rerr (Rabort Rtype_error))
      | Match env_v' => evaluate st (env with v := nsAppend (alist_to_ns env_v') env.v) [e]
    else (st,Rerr (Rabort Rtype_error)) -/
theorem evaluate_def {φ : Type} [Nonempty φ] :
    (∀ (st : state φ) (env : sem_env v), evaluate st env [] = (st,Rval [])) ∧
      (∀ (st : state φ) es (env : sem_env v) e2 e1,
         evaluate st env (e1::e2::es) =
         match evaluate st env [e1] with
         | (st',Rval v1) =>
             (match evaluate st' env (e2::es) with
              | (st'',Rval vs) => (st'',Rval (HD v1::vs))
              | (st'',Rerr v8) => (st'',Rerr v8))
         | (st',Rerr v10) => (st',Rerr v10)) ∧ (∀ (st : state φ) l (env : sem_env v), evaluate st env [Lit l] = (st,Rval [Litv l])) ∧
      (∀ (st : state φ) (env : sem_env v) e,
         evaluate st env [Raise e] =
         match evaluate st env [e] with | (st',Rval v) => (st',Rerr (Rraise (HD v))) | (st',Rerr v8) => (st',Rerr v8)) ∧
      (∀ (st : state φ) pes (env : sem_env v) e,
         evaluate st env [Handle e pes] =
         match evaluate st env [e] with
         | (st',Rval v7) => (st',Rval v7)
         | (st',Rerr (Rraise v)) =>
           if can_pmatch_all env.c st'.refs (MAP Prod.fst pes) v then evaluate_match st' env v pes v
           else (st',Rerr (Rabort Rtype_error))
         | (st',Rerr (Rabort v12)) => (st',Rerr (Rabort v12))) ∧
      (∀ (st : state φ) es (env : sem_env v) cn,
         evaluate st env [Con cn es] =
         if do_con_check env.c cn (LENGTH es) then
           match evaluate st env (REVERSE es) with
           | (st',Rval vs) =>
               (match build_conv env.c cn (REVERSE vs) with | none => (st',Rerr (Rabort Rtype_error)) | some v => (st',Rval [v]))
           | (st',Rerr v8) => (st',Rerr v8)
         else (st,Rerr (Rabort Rtype_error))) ∧
      (∀ (st : state φ) n (env : sem_env v),
         evaluate st env [Ident n] = match nsLookup env.v n with | none => (st,Rerr (Rabort Rtype_error)) | some v => (st,Rval [v])) ∧
      (∀ x (st : state φ) (env : sem_env v) e, evaluate st env [Fun x e] = (st,Rval [Closure env x e])) ∧
      (∀ (st : state φ) op es (env : sem_env v),
         evaluate st env [App op es] =
         match evaluate st env (REVERSE es) with
         | (st',Rval vs) =>
             if op = Opapp then
               match do_opapp (REVERSE vs) with
               | none => (st',Rerr (Rabort Rtype_error))
               | some (env',e) =>
                 if st'.clock = 0 then (st',Rerr (Rabort Rtimeout_error)) else evaluate (dec_clock st') env' [e]
             else if op = ThunkOp ForceThunk then
               match dest_thunk (REVERSE vs) st'.refs with
               | BadRef => (st',Rerr (Rabort Rtype_error))
               | NotThunk => (st',Rerr (Rabort Rtype_error))
               | IsThunk Evaluated v => (st',Rval [v])
               | IsThunk NotEvaluated v =>
                 match do_opapp [v, Conv none []] with
                 | none => (st',Rerr (Rabort Rtype_error))
                 | some (env',e) =>
                   if st'.clock = 0 then (st',Rerr (Rabort Rtimeout_error))
                   else
                     match evaluate (dec_clock st') env' [e] with
                     | (st2,Rval vs2) =>
                         (match update_thunk (REVERSE vs) st2.refs vs2 with
                          | none => (st2,Rerr (Rabort Rtype_error))
                          | some refs => ({st2 with refs := refs},Rval vs2))
                     | (st2,Rerr e) => (st2,Rerr e)
             else if op = Eval then
               match do_eval_init (REVERSE vs) st'.eval_state (itself.the_value : itself φ) with
               | none =>
                   (match do_eval_fail (REVERSE vs) st'.eval_state with
                    | none =>
                        (match do_eval_res (REVERSE vs) st' with
                         | (st1,Rval (env1,decs)) =>
                             if st1.clock = 0 then (st1,Rerr (Rabort Rtimeout_error))
                             else
                               (match evaluate_decs (dec_clock st1) env1 decs with
                                | (st2,Rval env2) =>
                                    (match declare_env st2.eval_state (extend_dec_env env2 env1) with
                                     | none => (st2,Rerr (Rabort Rtype_error))
                                     | some (x,es2) =>
                                       ({st2 with eval_state := reset_env_generation st'.eval_state es2},
                                        Rval [eval_result st'.eval_state x]))
                                | (st2,Rerr (Rraise v7)) =>
                                  ({st2 with eval_state := reset_env_generation st'.eval_state st2.eval_state},
                                   Rerr (Rraise v7))
                                | (st2,Rerr (Rabort a)) => (st2,Rerr (Rabort a)))
                         | (st1,Rerr e) => (st1,Rerr e))
                    | some v =>
                      ({st' with
                       ptr_eq_oracle := eval_fail_ptr_eq (REVERSE vs) st'.eval_state st'.refs st'.ptr_eq_oracle (itself.the_value : itself φ)},
                       Rval [v]))
               | some es' => ({st' with eval_state := some es'},Rval [Conv none []])
             else if op = PtrEq then
               match REVERSE vs with
               | [] => (st',Rerr (Rabort Rtype_error))
               | [v1] => (st',Rerr (Rabort Rtype_error))
               | [v1, v2] =>
                 (match do_eq v1 v2 with
                  | Eq_val b =>
                      ({st' with ptr_eq_oracle := UPDATE 0 (shift_seq 1 (st'.ptr_eq_oracle 0)) st'.ptr_eq_oracle},
                       Rval [Boolv (b ∧ st'.ptr_eq_oracle 0 0)])
                  | Eq_type_error => (st',Rerr (Rabort Rtype_error)))
               | v1::v2::v12::v13 => (st',Rerr (Rabort Rtype_error))
             else
               (match do_app (st'.refs,st'.ffi) op (REVERSE vs) with
                | none => (st',Rerr (Rabort Rtype_error))
                | some ((refs,ffi),r) => ({st' with refs := refs, ffi := ffi},list_result r))
         | (st',Rerr v17) => (st',Rerr v17)) ∧
      (∀ (st : state φ) lop (env : sem_env v) e2 e1,
         evaluate st env [Log lop e1 e2] =
         match evaluate st env [e1] with
         | (st',Rval v1) =>
             (match do_log lop (HD v1) e2 with
              | none => (st',Rerr (Rabort Rtype_error))
              | some (Exp e) => evaluate st' env [e]
              | some (Val v) => (st',Rval [v]))
         | (st',Rerr v9) => (st',Rerr v9)) ∧
      (∀ (st : state φ) (env : sem_env v) e3 e2 e1,
         evaluate st env [If e1 e2 e3] =
         match evaluate st env [e1] with
         | (st',Rval v) =>
             (match do_if (HD v) e2 e3 with | none => (st',Rerr (Rabort Rtype_error)) | some e => evaluate st' env [e])
         | (st',Rerr v8) => (st',Rerr v8)) ∧
      (∀ (st : state φ) pes (env : sem_env v) e,
         evaluate st env [Mat e pes] =
         match evaluate st env [e] with
         | (st',Rval v) =>
             if can_pmatch_all env.c st'.refs (MAP Prod.fst pes) (HD v) then evaluate_match st' env (HD v) pes bind_exn_v
             else (st',Rerr (Rabort Rtype_error))
         | (st',Rerr v8) => (st',Rerr v8)) ∧
      (∀ xo (st : state φ) (env : sem_env v) e2 e1,
         evaluate st env [Let xo e1 e2] =
         match evaluate st env [e1] with
         | (st',Rval v) => evaluate st' {env with v := nsOptBind xo (HD v) env.v} [e2]
         | (st',Rerr v8) => (st',Rerr v8)) ∧
      (∀ (st : state φ) funs (env : sem_env v) e,
         evaluate st env [Letrec funs e] =
         if ALL_DISTINCT (MAP (fun (x,_,_) => x) funs) then evaluate st {env with v := build_rec_env funs env env.v} [e]
         else (st,Rerr (Rabort Rtype_error))) ∧ (∀ t (st : state φ) (env : sem_env v) e, evaluate st env [Tannot e t] = evaluate st env [e]) ∧
      (∀ (st : state φ) l (env : sem_env v) e, evaluate st env [Lannot e l] = evaluate st env [e]) ∧
      (∀ (st : state φ) path (env : sem_env v) e,
         evaluate st env [Open path e] =
         match open_dec_env path env with
         | none => (st,Rerr (Rabort Rtype_error))
         | some opened => evaluate st (extend_dec_env opened env) [e]) ∧
      (∀ (st : state φ) sa (env : sem_env v) e,
         evaluate st env [Assert e sa] =
         match evaluate st env [e] with
         | (st',Rval v) => if check_shape env.c sa (HD v) then (st',Rval v) else (st',Rerr (Rabort Rtype_error))
         | (st',Rerr err) => (st',Rerr err)) ∧
      (∀ v (st : state φ) err_v (env : sem_env semanticPrimitives.v), evaluate_match st env v [] err_v = (st,Rerr (Rraise err_v))) ∧
      ∀ v (st : state φ) pes p err_v (env : sem_env semanticPrimitives.v) e,
        evaluate_match st env v ((p,e)::pes) err_v =
        if ALL_DISTINCT (pat_bindings p) then
          match pmatch env.c st.refs p v [] with
          | No_match => evaluate_match st env v pes err_v
          | Match_type_error => (st,Rerr (Rabort Rtype_error))
          | Match env_v' => evaluate st {env with v := nsAppend (alist_to_ns env_v') env.v} [e]
        else (st,Rerr (Rabort Rtype_error)) := by
  have h := full_evaluate_def (φ := φ)
  rcases h with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29⟩
  repeat' first | assumption | apply And.intro

/- HOL4: (∀v st err_v env. evaluate_match st env v [] err_v = (st,Rerr (Rraise err_v))) ∧
  ∀v st pes p err_v env e.
    evaluate_match st env v ((p,e)::pes) err_v =
    if ALL_DISTINCT (pat_bindings p) then
      case pmatch env.c st.refs p v [] of
        No_match => evaluate_match st env v pes err_v
      | Match_type_error => (st,Rerr (Rabort Rtype_error))
      | Match env_v' => evaluate st (env with v := nsAppend (alist_to_ns env_v') env.v) [e]
    else (st,Rerr (Rabort Rtype_error)) -/
theorem evaluate_match_def {φ : Type} [Nonempty φ] :
    (∀ v (st : state φ) err_v (env : sem_env semanticPrimitives.v), evaluate_match st env v [] err_v = (st,Rerr (Rraise err_v))) ∧
      ∀ v (st : state φ) pes p err_v (env : sem_env semanticPrimitives.v) e,
        evaluate_match st env v ((p,e)::pes) err_v =
        if ALL_DISTINCT (pat_bindings p) then
          match pmatch env.c st.refs p v [] with
          | No_match => evaluate_match st env v pes err_v
          | Match_type_error => (st,Rerr (Rabort Rtype_error))
          | Match env_v' => evaluate st {env with v := nsAppend (alist_to_ns env_v') env.v} [e]
        else (st,Rerr (Rabort Rtype_error)) := by
  constructor <;> intros <;> rw [evaluate_match]

/- HOL4: (∀st env. evaluate_decs st env [] = (st,Rval <|v := nsEmpty; c := nsEmpty|>)) ∧
  (∀st env ds d2 d1.
     evaluate_decs st env (d1::d2::ds) =
     case evaluate_decs st env [d1] of
       (st1,Rval env1) => (case evaluate_decs st1 (env1 +++ env) (d2::ds) of (st2,r) => (st2,combine_dec_result env1 r))
     | (st1,Rerr v7) => (st1,Rerr v7)) ∧
  (∀st p locs env e.
     evaluate_decs st env [Dlet locs p e] =
     if ALL_DISTINCT (pat_bindings p) ∧ check_exp_constructors env.c e then
       case evaluate st env [e] of
         (st',Rval v) =>
           (st',
            case pmatch env.c st'.refs p (HD v) [] of
              No_match => Rerr (Rraise bind_exn_v)
            | Match_type_error => Rerr (Rabort Rtype_error)
            | Match new_vals => Rval <|v := alist_to_ns new_vals; c := nsEmpty|>)
       | (st',Rerr err) => (st',Rerr err)
     else (st,Rerr (Rabort Rtype_error))) ∧
  (∀st locs funs env.
     evaluate_decs st env [Dletrec locs funs] =
     (st,
      if ALL_DISTINCT (MAP (λ(x,y,z). x) funs) ∧ EVERY (λ(f,n,e). check_exp_constructors env.c e) funs then
        Rval <|v := build_rec_env funs env nsEmpty; c := nsEmpty|>
      else Rerr (Rabort Rtype_error))) ∧
  (∀tds st locs env.
     evaluate_decs st env [Dtype locs tds] =
     if EVERY check_dup_ctors tds then
       (st with next_type_stamp := st.next_type_stamp + LENGTH tds,
        Rval <|v := nsEmpty; c := build_tdefs st.next_type_stamp tds|>)
     else (st,Rerr (Rabort Rtype_error))) ∧
  (∀tvs tn t st locs env. evaluate_decs st env [Dtabbrev locs tvs tn t] = (st,Rval <|v := nsEmpty; c := nsEmpty|>)) ∧
  (∀st n env.
     evaluate_decs st env [Denv n] =
     case declare_env st.eval_state env of
       NONE => (st,Rerr (Rabort Rtype_error))
     | SOME (x,es') => (st with eval_state := es',Rval <|v := nsSing n x; c := nsEmpty|>)) ∧
  (∀ts st locs env cn.
     evaluate_decs st env [Dexn locs cn ts] =
     (st with next_exn_stamp := st.next_exn_stamp + 1,
      Rval <|v := nsEmpty; c := nsSing cn (LENGTH ts,ExnStamp st.next_exn_stamp)|>)) ∧
  (∀st path locs env.
     evaluate_decs st env [Dopen locs path] =
     case open_dec_env path env of NONE => (st,Rerr (Rabort Rtype_error)) | SOME opened => (st,Rval opened)) ∧
  (∀st mn env ds.
     evaluate_decs st env [Dmod mn ds] =
     case evaluate_decs st env ds of
       (st',r) =>
         (st',case r of Rval env' => Rval <|v := nsLift mn env'.v; c := nsLift mn env'.c|> | Rerr err => Rerr err)) ∧
  ∀st lds env ds.
    evaluate_decs st env [Dlocal lds ds] =
    case evaluate_decs st env lds of
      (st1,Rval env1) => evaluate_decs st1 (env1 +++ env) ds
    | (st1,Rerr v7) => (st1,Rerr v7) -/
theorem evaluate_decs_def {φ : Type} [Nonempty φ] :
    (∀ (st : state φ) (env : sem_env v), evaluate_decs st env [] = (st,Rval { v := nsEmpty, c := nsEmpty })) ∧
      (∀ (st : state φ) (env : sem_env v) ds d2 d1,
         evaluate_decs st env (d1::d2::ds) =
         match evaluate_decs st env [d1] with
         | (st1,Rval env1) => (match evaluate_decs st1 (extend_dec_env env1 env) (d2::ds) with | (st2,r) => (st2,combine_dec_result env1 r))
         | (st1,Rerr v7) => (st1,Rerr v7)) ∧
      (∀ (st : state φ) p locs (env : sem_env v) e,
         evaluate_decs st env [Dlet locs p e] =
         if ALL_DISTINCT (pat_bindings p) ∧ check_exp_constructors env.c e then
           match evaluate st env [e] with
           | (st',Rval v) =>
               (st',
                match pmatch env.c st'.refs p (HD v) [] with
                | No_match => Rerr (Rraise bind_exn_v)
                | Match_type_error => Rerr (Rabort Rtype_error)
                | Match new_vals => Rval { v := alist_to_ns new_vals, c := nsEmpty })
           | (st',Rerr err) => (st',Rerr err)
         else (st,Rerr (Rabort Rtype_error))) ∧
      (∀ (st : state φ) locs funs (env : sem_env v),
         evaluate_decs st env [Dletrec locs funs] =
         (st,
          if ALL_DISTINCT (MAP (fun (x,_,_) => x) funs) ∧ EVERY (fun (_,_,e) => check_exp_constructors env.c e) funs then
            Rval { v := build_rec_env funs env nsEmpty, c := nsEmpty }
          else Rerr (Rabort Rtype_error))) ∧
      (∀ tds (st : state φ) locs (env : sem_env v),
         evaluate_decs st env [Dtype locs tds] =
         if EVERY check_dup_ctors tds then
           ({st with next_type_stamp := st.next_type_stamp + LENGTH tds},
            Rval { v := nsEmpty, c := build_tdefs st.next_type_stamp tds })
         else (st,Rerr (Rabort Rtype_error))) ∧
      (∀ tvs tn t (st : state φ) locs (env : sem_env v), evaluate_decs st env [Dtabbrev locs tvs tn t] = (st,Rval { v := nsEmpty, c := nsEmpty })) ∧
      (∀ (st : state φ) n (env : sem_env v),
         evaluate_decs st env [Denv n] =
         match declare_env st.eval_state env with
         | none => (st,Rerr (Rabort Rtype_error))
         | some (x,es') => ({st with eval_state := es'},Rval { v := nsSing n x, c := nsEmpty })) ∧
      (∀ ts (st : state φ) locs (env : sem_env v) cn,
         evaluate_decs st env [Dexn locs cn ts] =
         ({st with next_exn_stamp := st.next_exn_stamp + 1},
          Rval { v := nsEmpty, c := nsSing cn (LENGTH ts,ExnStamp st.next_exn_stamp) })) ∧
      (∀ (st : state φ) path locs (env : sem_env v),
         evaluate_decs st env [Dopen locs path] =
         match open_dec_env path env with | none => (st,Rerr (Rabort Rtype_error)) | some opened => (st,Rval opened)) ∧
      (∀ (st : state φ) mn (env : sem_env v) ds,
         evaluate_decs st env [Dmod mn ds] =
         match evaluate_decs st env ds with
         | (st',r) =>
             (st',match r with | Rval env' => Rval { v := nsLift mn env'.v, c := nsLift mn env'.c } | Rerr err => Rerr err)) ∧
      ∀ (st : state φ) lds (env : sem_env v) ds,
        evaluate_decs st env [Dlocal lds ds] =
        match evaluate_decs st env lds with
        | (st1,Rval env1) => evaluate_decs st1 (extend_dec_env env1 env) ds
        | (st1,Rerr v7) => (st1,Rerr v7) := by
  have h := full_evaluate_def (φ := φ)
  rcases h with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h⟩
  exact h

/- HOL4: ∀P1 P2.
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
theorem evaluate_ind {φ : Type} [Nonempty φ] :
    ∀ (P1 : state φ → sem_env v → List exp → Prop)
          (P2 : state φ → sem_env v → v → List (pat × exp) → v → Prop),
        (∀ (st : state φ) (env : sem_env v), P1 st env []) ∧
        (∀ (st : state φ) (env : sem_env v) e1 e2 es,
           (∀ st' v1, evaluate st env [e1] = (st',Rval v1) → P1 st' env (e2::es)) ∧ P1 st env [e1] → P1 st env (e1::e2::es)) ∧
        (∀ (st : state φ) (env : sem_env v) l, P1 st env [Lit l]) ∧ (∀ (st : state φ) (env : sem_env v) e, P1 st env [e] → P1 st env [Raise e]) ∧
        (∀ (st : state φ) (env : sem_env v) e pes,
           (∀ st' v,
              evaluate st env [e] = (st',Rerr (Rraise v)) ∧ can_pmatch_all env.c st'.refs (MAP Prod.fst pes) v →
              P2 st' env v pes v) ∧ P1 st env [e] →
           P1 st env [Handle e pes]) ∧
        (∀ (st : state φ) (env : sem_env v) cn es, (do_con_check env.c cn (LENGTH es) → P1 st env (REVERSE es)) → P1 st env [Con cn es]) ∧
        (∀ (st : state φ) (env : sem_env v) n, P1 st env [Ident n]) ∧ (∀ (st : state φ) (env : sem_env v) x e, P1 st env [Fun x e]) ∧
        (∀ (st : state φ) (env : sem_env v) op es,
           (∀ st' vs env' e,
              evaluate st env (REVERSE es) = (st',Rval vs) ∧ op = Opapp ∧ do_opapp (REVERSE vs) = some (env',e) ∧
              st'.clock ≠ 0 →
              P1 (dec_clock st') env' [e]) ∧
           (∀ st' vs v env' e,
              evaluate st env (REVERSE es) = (st',Rval vs) ∧ op ≠ Opapp ∧ op = ThunkOp ForceThunk ∧
              dest_thunk (REVERSE vs) st'.refs = IsThunk NotEvaluated v ∧ do_opapp [v, Conv none []] = some (env',e) ∧
              st'.clock ≠ 0 →
              P1 (dec_clock st') env' [e]) ∧ P1 st env (REVERSE es) →
           P1 st env [App op es]) ∧
        (∀ (st : state φ) (env : sem_env v) lop e1 e2,
           (∀ st' v1 e, evaluate st env [e1] = (st',Rval v1) ∧ do_log lop (HD v1) e2 = some (Exp e) → P1 st' env [e]) ∧
           P1 st env [e1] →
           P1 st env [Log lop e1 e2]) ∧
        (∀ (st : state φ) (env : sem_env v) e1 e2 e3,
           (∀ st' v e, evaluate st env [e1] = (st',Rval v) ∧ do_if (HD v) e2 e3 = some e → P1 st' env [e]) ∧ P1 st env [e1] →
           P1 st env [If e1 e2 e3]) ∧
        (∀ (st : state φ) (env : sem_env v) e pes,
           (∀ st' v,
              evaluate st env [e] = (st',Rval v) ∧ can_pmatch_all env.c st'.refs (MAP Prod.fst pes) (HD v) →
              P2 st' env (HD v) pes bind_exn_v) ∧ P1 st env [e] →
           P1 st env [Mat e pes]) ∧
        (∀ (st : state φ) (env : sem_env v) xo e1 e2,
           (∀ st' v, evaluate st env [e1] = (st',Rval v) → P1 st' {env with v := nsOptBind xo (HD v) env.v} [e2]) ∧
           P1 st env [e1] →
           P1 st env [Let xo e1 e2]) ∧
        (∀ (st : state φ) (env : sem_env v) funs e,
           (ALL_DISTINCT (MAP (fun (x,_,_) => x) funs) → P1 st {env with v := build_rec_env funs env env.v} [e]) →
           P1 st env [Letrec funs e]) ∧ (∀ (st : state φ) (env : sem_env v) e t, P1 st env [e] → P1 st env [Tannot e t]) ∧
        (∀ (st : state φ) (env : sem_env v) e l, P1 st env [e] → P1 st env [Lannot e l]) ∧
        (∀ (st : state φ) (env : sem_env v) path e,
           (∀ opened, open_dec_env path env = some opened → P1 st (extend_dec_env opened env) [e]) → P1 st env [Open path e]) ∧
        (∀ (st : state φ) (env : sem_env v) e sa, P1 st env [e] → P1 st env [Assert e sa]) ∧ (∀ (st : state φ) (env : sem_env v) v err_v, P2 st env v [] err_v) ∧
        (∀ (st : state φ) (env : sem_env v) v p e pes err_v,
           (∀ env_v',
              ALL_DISTINCT (pat_bindings p) ∧ pmatch env.c st.refs p v [] = Match env_v' →
              P1 st {env with v := nsAppend (alist_to_ns env_v') env.v} [e]) ∧
           (ALL_DISTINCT (pat_bindings p) ∧ pmatch env.c st.refs p v [] = No_match → P2 st env v pes err_v) →
           P2 st env v ((p,e)::pes) err_v) →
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

/- HOL4: ∀P2.
    (∀st env v err_v. P2 st env v [] err_v) ∧
    (∀st env v p e pes err_v.
       (ALL_DISTINCT (pat_bindings p) ∧ pmatch env.c st.refs p v [] = No_match ⇒ P2 st env v pes err_v) ⇒
       P2 st env v ((p,e)::pes) err_v) ⇒
    ∀v0 v1 v2 v3 v4. P2 v0 v1 v2 v3 v4 -/
theorem evaluate_match_ind {φ : Type} [Nonempty φ] :
    ∀ (P2 : state φ → sem_env v → v → List (pat × exp) → v → Prop),
        (∀ (st : state φ) (env : sem_env v) v err_v, P2 st env v [] err_v) ∧
        (∀ (st : state φ) (env : sem_env v) v p e pes err_v,
           (ALL_DISTINCT (pat_bindings p) ∧ pmatch env.c st.refs p v [] = No_match → P2 st env v pes err_v) →
           P2 st env v ((p,e)::pes) err_v) →
        ∀ v0 v1 v2 v3 v4, P2 v0 v1 v2 v3 v4 := by
  intro P h st env x ps y
  induction ps with
  | nil => exact h.1 _ _ _ _
  | cons a ps ih =>
    obtain ⟨p,e⟩ := a
    exact h.2 _ _ _ _ _ _ _ (fun _ => ih)

/- HOL4: ∀P. (∀st env. P st env []) ∧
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
theorem evaluate_decs_ind {φ : Type} [Nonempty φ] :
    ∀ (P : state φ → sem_env v → List dec → Prop), (∀ (st : state φ) (env : sem_env v), P st env []) ∧
          (∀ (st : state φ) (env : sem_env v) d1 d2 ds,
             (∀ st1 env1, evaluate_decs st env [d1] = (st1,Rval env1) → P st1 (extend_dec_env env1 env) (d2::ds)) ∧ P st env [d1] →
             P st env (d1::d2::ds)) ∧ (∀ (st : state φ) (env : sem_env v) locs p e, P st env [Dlet locs p e]) ∧
          (∀ (st : state φ) (env : sem_env v) locs funs, P st env [Dletrec locs funs]) ∧ (∀ (st : state φ) (env : sem_env v) locs tds, P st env [Dtype locs tds]) ∧
          (∀ (st : state φ) (env : sem_env v) locs tvs tn t, P st env [Dtabbrev locs tvs tn t]) ∧ (∀ (st : state φ) (env : sem_env v) n, P st env [Denv n]) ∧
          (∀ (st : state φ) (env : sem_env v) locs cn ts, P st env [Dexn locs cn ts]) ∧ (∀ (st : state φ) (env : sem_env v) locs path, P st env [Dopen locs path]) ∧
          (∀ (st : state φ) (env : sem_env v) mn ds, P st env ds → P st env [Dmod mn ds]) ∧
          (∀ (st : state φ) (env : sem_env v) lds ds,
             (∀ st1 env1, evaluate_decs st env lds = (st1,Rval env1) → P st1 (extend_dec_env env1 env) ds) ∧ P st env lds →
             P st env [Dlocal lds ds]) →
          ∀ v0 v1 v2, P v0 v1 v2 := by
  rintro P ⟨hn,hc,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ st env ds
  induction ds using WellFounded.induction (_root_.measure (fun l : List dec => sizeOf l)).wf generalizing st env with
  | h ds ih =>
    change ∀ x : List dec, sizeOf x < sizeOf ds → ∀ st env, P st env x at ih
    rcases ds with _|⟨d,_|⟨e,ds⟩⟩
    · exact hn _ _
    · cases d <;> first | apply h1 | apply h2 | apply h3 | apply h4 | apply h5 | apply h6 | apply h7 | apply h8 | apply h9
      all_goals try constructor
      all_goals intros; apply ih; simp <;> omega
    · apply hc
      constructor <;> intros <;> apply ih <;> simp <;> try omega
      all_goals cases e <;> simp <;> omega

end evalSem
