import CakeML.Semantics.Proofs.EvaluateProps

noncomputable section
open Classical
namespace evaluate_dec
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps

/- HOL4: Definition evaluate_dec_list_def:
  evaluate_dec_list st env [] = (st,Rval <|v := nsEmpty; c := nsEmpty|>)
  ∧
  evaluate_dec_list st env (d1::d2::ds) =
    (case evaluate_dec_list st env [d1] of
       (st1,Rval env1) =>
         (case evaluate_dec_list st1 (extend_dec_env env1 env) (d2::ds) of
            (st2,r) => (st2,combine_dec_result env1 r))
     | (st1,Rerr v7) => (st1,Rerr v7))
  ∧
  evaluate_dec_list st env [Dlet locs p e] =
    (if ALL_DISTINCT (pat_bindings p)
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
  evaluate_dec_list st env [Dletrec locs funs] =
    (st,
     if ALL_DISTINCT (MAP (λ(x,y,z). x) funs)
     then
       Rval <|v := build_rec_env funs env nsEmpty; c := nsEmpty|>
     else Rerr (Rabort Rtype_error))
  ∧
  evaluate_dec_list st env [Dtype locs tds] =
    (if EVERY check_dup_ctors tds then
       (st with next_type_stamp := st.next_type_stamp + LENGTH tds,
        Rval <|v := nsEmpty; c := build_tdefs st.next_type_stamp tds|>)
     else (st,Rerr (Rabort Rtype_error)))
  ∧
  evaluate_dec_list st env [Dtabbrev locs tvs tn t] =
    (st,Rval <|v := nsEmpty; c := nsEmpty|>)
  ∧
  evaluate_dec_list st env [Denv n] =
    (case declare_env st.eval_state env of
       NONE => (st,Rerr (Rabort Rtype_error))
     | SOME (x,es') =>
       (st with eval_state := es',Rval <|v := nsSing n x; c := nsEmpty|>))
  ∧
  evaluate_dec_list st env [Dexn locs cn ts] =
    (st with next_exn_stamp := st.next_exn_stamp + 1,
     Rval
       [HOL4 proof text removed]
         c := nsSing cn (LENGTH ts,ExnStamp st.next_exn_stamp)|>)
  ∧
  evaluate_dec_list st env [Dopen locs path] =
    (case open_dec_env path env of
       NONE => (st,Rerr (Rabort Rtype_error))
     | SOME opened => (st,Rval opened))
  ∧
  evaluate_dec_list st env [Dmod mn ds] =
    (case evaluate_dec_list st env ds of
       (st',r) =>
         (st',
          case r of
            Rval env' =>
              Rval <|v := nsLift mn env'.v; c := nsLift mn env'.c|>
          | Rerr err => Rerr err))
  ∧
  evaluate_dec_list st env [Dlocal lds ds] =
    case evaluate_dec_list st env lds of
      (st1,Rval env1) => evaluate_dec_list st1 (extend_dec_env env1 env) ds
    | (st1,Rerr v7) => (st1,Rerr v7) -/
def evaluate_dec_list {φ : Type} (st : state φ) (env : sem_env v) :
    List dec → state φ × result (sem_env v) v
  | [] => (st, Rval { v := nsEmpty, c := nsEmpty })
  | d1 :: d2 :: ds =>
    match evaluate_dec_list st env [d1] with
    | (st1, Rval env1) =>
      match evaluate_dec_list st1 (extend_dec_env env1 env) (d2 :: ds) with
      | (st2, r) => (st2, combine_dec_result env1 r)
    | (st1, Rerr v7) => (st1, Rerr v7)
  | [Dlet _ p e] =>
    if ALL_DISTINCT (pat_bindings p) then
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
     if ALL_DISTINCT (MAP (fun (x, _y, _z) => x) funs)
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
    match evaluate_dec_list st env ds with
    | (st', r) =>
      (st',
       match r with
       | Rval env' => Rval { v := nsLift mn env'.v, c := nsLift mn env'.c }
       | Rerr err => Rerr err)
  | [Dlocal lds ds] =>
    match evaluate_dec_list st env lds with
    | (st1, Rval env1) => evaluate_dec_list st1 (extend_dec_env env1 env) ds
    | (st1, Rerr v7) => (st1, Rerr v7)
termination_by ds => sizeOf ds
decreasing_by all_goals simp_wf <;> first | omega | (cases d2 <;> simp <;> omega)

/- HOL4: Definition no_ptr_eq_dec_def[simp]:
  (no_ptr_eq_dec (Dlet locs p e) = no_ptr_eq e) ∧
  (no_ptr_eq_dec (Dletrec locs funs) = T) ∧
  (no_ptr_eq_dec (Dtype locs tds) = T) ∧
  (no_ptr_eq_dec (Dtabbrev locs tvs tn t) = T) ∧
  (no_ptr_eq_dec (Dexn locs cn ts) = T) ∧
  (no_ptr_eq_dec (Denv n) = T) ∧
  (no_ptr_eq_dec (Dopen locs path) = T) ∧
  (no_ptr_eq_dec (Dmod mn ds) = EVERY no_ptr_eq_dec ds) ∧
  (no_ptr_eq_dec (Dlocal lds ds) =
    (EVERY no_ptr_eq_dec lds ∧ EVERY no_ptr_eq_dec ds)) -/
def no_ptr_eq_dec : dec → Prop
  | .Dlet _ _ e => no_ptr_eq e
  | .Dmod _ ds => ∀ d ∈ ds, no_ptr_eq_dec d
  | .Dlocal l ds => (∀ d ∈ l, no_ptr_eq_dec d) ∧ (∀ d ∈ ds, no_ptr_eq_dec d)
  | _ => True
termination_by d => sizeOf d
decreasing_by all_goals have := List.sizeOf_lt_of_mem (by assumption); simp_wf; omega

/- HOL4: Definition evaluate_dec_list_with_clock_def:
  evaluate_dec_list_with_clock st env k prog =
    let (st',r) =
      evaluate_dec_list (st with clock := k) env prog
    in (st'.ffi,r) -/
def evaluate_dec_list_with_clock {φ : Type} (st : semanticPrimitives.state φ)
    (env : semanticPrimitives.sem_env semanticPrimitives.v) (k : Nat) (prog : List dec) :
    ffi_state φ × result (semanticPrimitives.sem_env semanticPrimitives.v) semanticPrimitives.v :=
  match evaluate_dec_list { st with clock := k } env prog with
  | (st', r) => (st'.ffi, r)

/- HOL4: Definition semantics_dec_list_determ_def:
  (semantics_dec_list_determ st env prog (Terminate outcome io_list) ⇔
    (* there is a clock for which evaluation terminates, either internally or via
       FFI, and the accumulated io events match the given io_list *)
    (?k ffi r.
      evaluate_dec_list_with_clock st env k prog = (ffi,r) ∧
      (case r of
       | Rerr (Rabort (Rffi_error outcome')) =>
         outcome = FFI_outcome (outcome')
       | r => r ≠ Rerr (Rabort Rtimeout_error) ∧ outcome = Success) ∧
      (io_list = ffi.io_events) ∧
      (r ≠ Rerr (Rabort Rtype_error)))) ∧
  (semantics_dec_list_determ st env prog (Diverge io_trace) ⇔
    (* for all clocks, evaluation times out *)
    (!k. ?ffi.
      (evaluate_dec_list_with_clock st env k prog =
          (ffi, Rerr (Rabort Rtimeout_error)))) ∧
    (* the io_trace is the least upper bound of the set of traces
       produced for each clock *)
     lprefix_lub
       (IMAGE
         (λk. fromList (FST (evaluate_dec_list_with_clock st env k prog)).io_events)
         UNIV)
       io_trace) ∧
  (semantics_dec_list_determ st env prog Fail ⇔
    (* there is a clock for which evaluation produces a runtime type error *)
    ∃k.
      SND(evaluate_dec_list_with_clock st env k prog) = Rerr (Rabort Rtype_error)) -/
def semantics_dec_list_determ {φ : Type} (st : semanticPrimitives.state φ)
    (env : semanticPrimitives.sem_env semanticPrimitives.v) (prog : List dec) : behaviour → Prop
  | Terminate oc io_list =>
    ∃ k f r,
      evaluate_dec_list_with_clock st env k prog = (f, r) ∧
      (match r with
       | Rerr (Rabort (Rffi_error outcome')) => oc = FFI_outcome outcome'
       | r => r ≠ Rerr (Rabort Rtimeout_error) ∧ oc = Success) ∧
      io_list = f.io_events ∧
      r ≠ Rerr (Rabort Rtype_error)
  | Diverge io_trace =>
    (∀ k, ∃ f, evaluate_dec_list_with_clock st env k prog = (f, Rerr (Rabort Rtimeout_error))) ∧
    lprefix_lub
      (IMAGE (fun k => llist.fromList (evaluate_dec_list_with_clock st env k prog).1.io_events) UNIV)
      io_trace
  | Fail => ∃ k, (evaluate_dec_list_with_clock st env k prog).2 = Rerr (Rabort Rtype_error)

/- HOL4: Definition semantics_dec_list_def:
  semantics_dec_list st env prog b ⇔
    (* the pointer equality and eval oracles are adversarial: a program
       behaves as it does under some oracles *)
    ∃po eo. semantics_dec_list_determ
              (st with <| ptr_eq_oracle := po; eval_oracle := eo |>) env prog b -/
def semantics_dec_list {φ : Type} (st : semanticPrimitives.state φ)
    (env : semanticPrimitives.sem_env semanticPrimitives.v) (prog : List dec) (b : behaviour) : Prop :=
  ∃ po eo, semantics_dec_list_determ { st with ptr_eq_oracle := po, eval_oracle := eo } env prog b


mutual
/- HOL4: Definition check_cons_dec_list_def:
  check_cons_dec_list ^env_c [] = SOME nsEmpty
  ∧
  check_cons_dec_list env_c (d1::ds) =
    (case check_cons_dec env_c d1 of
     | NONE => NONE
     | SOME env_c0 =>
       case check_cons_dec_list (nsAppend env_c0 env_c) ds of
       | NONE => NONE
       | SOME env_c1 => SOME (nsAppend env_c1 env_c0))
  ∧
  check_cons_dec env_c (Dlet locs p e) =
    (if check_exp_constructors env_c e
     then SOME nsEmpty else NONE)
  ∧
  check_cons_dec env_c (Dletrec locs funs) =
    (if EVERY (λ(f,n,e). check_exp_constructors env_c e) funs
     then SOME nsEmpty else NONE)
  ∧
  check_cons_dec env_c (Dtype locs tds) =
    (SOME (build_tdefs 0 tds))
  ∧
  check_cons_dec env_c (Dtabbrev locs tvs tn t) = SOME nsEmpty
  ∧
  check_cons_dec env_c (Dopen locs path) = nsOpen path env_c
  ∧
  check_cons_dec env_c (Denv _) = SOME nsEmpty
  ∧
  check_cons_dec env_c (Dexn locs cn ts) =
    SOME (nsSing cn (LENGTH ts,ExnStamp 0))
  ∧
  check_cons_dec env_c (Dmod mn ds) =
    (case check_cons_dec_list env_c ds of
     | NONE => NONE
     | SOME env_c0 => SOME (nsLift mn env_c0))
  ∧
  check_cons_dec env_c (Dlocal lds ds) =
    case check_cons_dec_list env_c lds of
    | NONE => NONE
    | SOME env_c0 => check_cons_dec_list (nsAppend env_c0 env_c) ds -/
def check_cons_dec_list (c : env_ctor) : List dec → Option env_ctor
  | [] => some nsEmpty
  | d :: ds => do
    let a ← check_cons_dec c d
    let b ← check_cons_dec_list (nsAppend a c) ds
    return nsAppend b a

/- HOL4: Definition check_cons_dec_list_def:
  check_cons_dec_list ^env_c [] = SOME nsEmpty
  ∧
  check_cons_dec_list env_c (d1::ds) =
    (case check_cons_dec env_c d1 of
     | NONE => NONE
     | SOME env_c0 =>
       case check_cons_dec_list (nsAppend env_c0 env_c) ds of
       | NONE => NONE
       | SOME env_c1 => SOME (nsAppend env_c1 env_c0))
  ∧
  check_cons_dec env_c (Dlet locs p e) =
    (if check_exp_constructors env_c e
     then SOME nsEmpty else NONE)
  ∧
  check_cons_dec env_c (Dletrec locs funs) =
    (if EVERY (λ(f,n,e). check_exp_constructors env_c e) funs
     then SOME nsEmpty else NONE)
  ∧
  check_cons_dec env_c (Dtype locs tds) =
    (SOME (build_tdefs 0 tds))
  ∧
  check_cons_dec env_c (Dtabbrev locs tvs tn t) = SOME nsEmpty
  ∧
  check_cons_dec env_c (Dopen locs path) = nsOpen path env_c
  ∧
  check_cons_dec env_c (Denv _) = SOME nsEmpty
  ∧
  check_cons_dec env_c (Dexn locs cn ts) =
    SOME (nsSing cn (LENGTH ts,ExnStamp 0))
  ∧
  check_cons_dec env_c (Dmod mn ds) =
    (case check_cons_dec_list env_c ds of
     | NONE => NONE
     | SOME env_c0 => SOME (nsLift mn env_c0))
  ∧
  check_cons_dec env_c (Dlocal lds ds) =
    case check_cons_dec_list env_c lds of
    | NONE => NONE
    | SOME env_c0 => check_cons_dec_list (nsAppend env_c0 env_c) ds -/
def check_cons_dec (c : env_ctor) : dec → Option env_ctor
  | .Dlet _ _ e => if check_exp_constructors c e then some nsEmpty else none
  | .Dletrec _ fs => if EVERY (fun p => check_exp_constructors c p.2.2) fs then some nsEmpty else none
  | .Dtype _ t => some (build_tdefs 0 t)
  | .Dtabbrev .. | .Denv _ => some nsEmpty
  | .Dopen _ p => nsOpen p c
  | .Dexn _ n ts => some (nsSing n (ts.length, ExnStamp 0))
  | .Dmod n ds => (check_cons_dec_list c ds).map (nsLift n)
  | .Dlocal l ds => (check_cons_dec_list c l).bind fun a => check_cons_dec_list (nsAppend a c) ds
end

/- HOL4: Definition con_check_eqv_def:
  con_check_eqv (x: (mlstring, mlstring, num # stamp) namespace)
                (y: (mlstring, mlstring, num # stamp) namespace) ⇔
    case (x,y) of
    | (Bind xs ys, Bind xs1 ys1) =>
         LIST_REL (λ(a,x1,_) (b,y1,_). a = b ∧ x1 = y1) xs xs1 ∧
         LIST_REL (λ(a,x1) (b,y1). a = b ∧ con_check_eqv x1 y1) ys ys1 -/
def con_check_eqv : env_ctor → env_ctor → Prop
  | .Bind xs ys, .Bind xs' ys' =>
    LIST_REL (fun a b => a.1 = b.1 ∧ a.2.1 = b.2.1) xs xs' ∧
    ys.length = ys'.length ∧
    ∀ i (h : i < ys.length) (h' : i < ys'.length),
      ys[i].1 = ys'[i].1 ∧ con_check_eqv ys[i].2 ys'[i].2
termination_by x _ => sizeOf x
decreasing_by
  have g := List.sizeOf_lt_of_mem (List.getElem_mem h)
  have z : ∀ p : mlstring × env_ctor, sizeOf p.2 < sizeOf p := by rintro ⟨_,_⟩; simp; omega
  exact Nat.lt_trans (z _) (Nat.lt_trans g (by simp; omega))

/- HOL4: (∀(st:'ffi state) env es st' res.
    EVERY no_ptr_eq es ∧ evaluate st env es = (st',res) ⇒
    ∀po eo. evaluate (st with <| ptr_eq_oracle := po; eval_oracle := eo |>)
              env es =
            (st' with <| ptr_eq_oracle := po; eval_oracle := eo |>,res)) ∧
  (∀(st:'ffi state) env v pes err_v st' res.
    EVERY (λ(p,e). no_ptr_eq e) pes ∧
    evaluate_match st env v pes err_v = (st',res) ⇒
    ∀po eo. evaluate_match
              (st with <| ptr_eq_oracle := po; eval_oracle := eo |>)
              env v pes err_v =
            (st' with <| ptr_eq_oracle := po; eval_oracle := eo |>,res)) -/
end evaluate_dec

namespace Aux.M5PartB
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps

theorem exprOracles {φ : Type} (n : Nat) :
    (∀ (st : state φ) env (es : List exp) st' res, sizeOf es = n →
      EVERY no_ptr_eq es ∧ evaluate st env es = (st', res) →
      ∀ po eo, evaluate { st with ptr_eq_oracle := po, eval_oracle := eo } env es =
        ({ st' with ptr_eq_oracle := po, eval_oracle := eo }, res)) ∧
    (∀ (st : state φ) env x (pes : List (pat × exp)) err_v st' res, sizeOf pes = n →
      EVERY (fun pe => no_ptr_eq pe.2) pes ∧ evaluate_match st env x pes err_v = (st', res) →
      ∀ po eo, evaluate_match { st with ptr_eq_oracle := po, eval_oracle := eo } env x pes err_v =
        ({ st' with ptr_eq_oracle := po, eval_oracle := eo }, res)) := by
  have run {s : state φ} {env es t r} (he : evaluate s env es = (t,r))
      (lt : sizeOf es < n) (ok : EVERY no_ptr_eq es) :=
    (exprOracles (sizeOf es)).1 s env es t r rfl ⟨ok,he⟩
  have rows {s : state φ} {env x ps err t r} (he : evaluate_match s env x ps err = (t,r))
      (lt : sizeOf ps < n) (ok : EVERY (fun pe => no_ptr_eq pe.2) ps) :=
    (exprOracles (sizeOf ps)).2 s env x ps err t r rfl ⟨ok,he⟩
  constructor
  case' left =>
    rintro s env es t r rfl ⟨ok,he⟩ po eo
    rcases es with _ | ⟨e, _ | ⟨d,tail⟩⟩
    case' cons.nil => cases e
    case' cons.cons => have ht := Aux.list_sizeOf_pos tail
    all_goals
      rw [evaluate] at he ⊢
      try rw [Aux.fix_clock_eval] at he ⊢
  case' right =>
    rintro s env x ps err t r rfl ⟨ok,he⟩ po eo
    rcases ps with _ | ⟨⟨pat,e⟩,tail⟩
    case' cons => have ht := Aux.list_sizeOf_pos tail
    all_goals rw [evaluate_match] at he ⊢
  all_goals
    simp only [EVERY, and_true, no_ptr_eq] at ok
    repeat' obtain ⟨leftOk,ok⟩ := ok
    try simp only [*] at he ⊢
    try contradiction
    repeat' (split at he <;> rename_i h <;> first
      | contradiction
      | (have step := run h (by simp [REVERSE, Aux.sizeOf_reverse] <;> omega)
           (by first | assumption | (simp only [evaluateProps.Aux.every_reverse,EVERY,and_true] <;> solve_by_elim [And.intro])) po eo
         try rw [step]
         try dsimp only
         try simp only [*] at he)
      | (guard_hyp h : do_log _ _ _ = some (Exp _); obtain rfl := Aux.do_log_exp h)
      | (guard_hyp h : do_if _ _ _ = some _; rcases Aux.do_if_exp h with rfl | rfl)
      | skip)
  all_goals
    try (have final := run he (by simp [REVERSE, Aux.sizeOf_reverse] <;> omega)
          (by first | assumption | (simp only [evaluateProps.Aux.every_reverse, EVERY,and_true] <;> solve_by_elim [And.intro])) po eo)
    try (have final := rows he (by simp <;> omega) (by assumption) po eo)
    clear run rows
    try (injection he with ht hr; subst t r)
    simp_all (config := {failIfUnchanged := false}) only [if_true,if_false,true_and]
    all_goals first | rfl | assumption | (rw [final]; cases r <;> first | rfl | exact False.elim (h _ _ rfl))
termination_by n
decreasing_by all_goals assumption

end Aux.M5PartB

namespace evaluate_dec
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps

theorem evaluate_no_ptr_eq_oracles {φ : Type} :
    (∀ (st : state φ) env es st' res,
      EVERY no_ptr_eq es ∧ evaluate st env es = (st', res) →
      ∀ po eo, evaluate { st with ptr_eq_oracle := po, eval_oracle := eo } env es =
        ({ st' with ptr_eq_oracle := po, eval_oracle := eo }, res)) ∧
    (∀ (st : state φ) env x (pes : List (pat × exp)) err_v st' res,
      EVERY (fun pe => no_ptr_eq pe.2) pes ∧ evaluate_match st env x pes err_v = (st', res) →
      ∀ po eo, evaluate_match { st with ptr_eq_oracle := po, eval_oracle := eo } env x pes err_v =
        ({ st' with ptr_eq_oracle := po, eval_oracle := eo }, res)) := by
  exact ⟨fun s e xs t r => (Aux.M5PartB.exprOracles _).1 s e xs t r rfl,
    fun s e x ps err t r => (Aux.M5PartB.exprOracles _).2 s e x ps err t r rfl⟩

/- HOL4: ∀(st:'ffi state) env ds st' res.
    EVERY no_ptr_eq_dec ds ∧ evaluate_dec_list st env ds = (st',res) ⇒
    ∀po eo. evaluate_dec_list
              (st with <| ptr_eq_oracle := po; eval_oracle := eo |>) env ds =
            (st' with <| ptr_eq_oracle := po; eval_oracle := eo |>,res) -/
end evaluate_dec

namespace Aux.M5PartB
open HOL

theorem everyMem {α : Type} (P : α → Prop) (xs : List α) :
    EVERY P xs ↔ ∀ x ∈ xs, P x := by
  induction xs <;> simp_all [EVERY]

theorem rtcJoin {α : Type} {r : α → α → Prop} {a b c : α} (h : RTC r a b) (k : RTC r b c) :
    RTC r a c := by
  induction h with
  | refl => exact k
  | step x y z h _ ih => exact .step _ _ _ h (ih k)

end Aux.M5PartB

namespace evaluate_dec
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps Aux.M5PartB

theorem evaluate_dec_list_no_ptr_eq_oracles {φ : Type} :
    ∀ (st : state φ) env ds st' res,
      EVERY no_ptr_eq_dec ds ∧ evaluate_dec_list st env ds = (st', res) →
      ∀ po eo, evaluate_dec_list { st with ptr_eq_oracle := po, eval_oracle := eo } env ds =
        ({ st' with ptr_eq_oracle := po, eval_oracle := eo }, res) := by
  intro s env ds
  induction s, env, ds using evaluate_dec_list.induct
  all_goals
    intro t z ⟨hc,h⟩ po eo
    rw [evaluate_dec_list] at h ⊢
  case case2 s env d e ds u A ha w r hb ia ib =>
    simp only [ha,hb] at h
    injection h with e1 e2
    subst t z
    simp only [EVERY, and_true, no_ptr_eq_dec, ← everyMem] at hc
    have a1 := ia _ _ ⟨by simpa [EVERY] using hc.1,ha⟩ po eo
    have b1 := ib _ _ ⟨by simpa [EVERY] using hc.2,hb⟩ po eo
    simp only [a1,b1]
  case case3 s env d e ds u err ha ia =>
    simp only [ha] at h
    injection h with e1 e2
    subst t z
    simp only [EVERY, and_true, no_ptr_eq_dec, ← everyMem] at hc
    have a1 := ia _ _ ⟨by simpa [EVERY] using hc.1,ha⟩ po eo
    simp only [a1]
  case case4 s env a pat e hd u x ha =>
    simp only [ha,hd,if_true] at h
    injection h with e1 e2
    subst t z
    simp only [EVERY, and_true, no_ptr_eq_dec, ← everyMem] at hc
    have a1 := evaluate_no_ptr_eq_oracles.1 s env [e] _ _ ⟨by simpa [EVERY] using hc,ha⟩ po eo
    simp only [hd,if_true,a1]
  case case5 s env a pat e hd u err ha =>
    simp only [ha,hd,if_true] at h
    injection h with e1 e2
    subst t z
    simp only [EVERY, and_true, no_ptr_eq_dec, ← everyMem] at hc
    have a1 := evaluate_no_ptr_eq_oracles.1 s env [e] _ _ ⟨by simpa [EVERY] using hc,ha⟩ po eo
    simp only [hd,if_true,a1]
  case case16 s env m ds u r ha ia =>
    simp only [ha] at h
    injection h with e1 e2
    subst t z
    simp only [EVERY, and_true, no_ptr_eq_dec, ← everyMem] at hc
    have a1 := ia _ _ ⟨hc,ha⟩ po eo
    simp only [a1]
  case case17 s env l ds u A ha ia ib =>
    simp only [ha] at h
    simp only [EVERY, and_true, no_ptr_eq_dec, ← everyMem] at hc
    have a1 := ia _ _ ⟨hc.1,ha⟩ po eo
    have b1 := ib _ _ ⟨hc.2,h⟩ po eo
    simp only [a1,b1]
  case case18 s env l ds u err ha ia =>
    simp only [ha] at h
    injection h with e1 e2
    subst t z
    simp only [EVERY, and_true, no_ptr_eq_dec, ← everyMem] at hc
    have a1 := ia _ _ ⟨hc.1,ha⟩ po eo
    simp only [a1]
  all_goals
    try simp only [*] at h ⊢
    repeat' (split at h <;> try contradiction)
    all_goals
      injection h with e1 e2
      subst t z
      
      try simp only [*]
      all_goals rfl

/- HOL4: ∀(st:'ffi state) env ds st' res.
    EVERY no_ptr_eq_dec ds ∧ evaluate_dec_list st env ds = (st',res) ⇒
    st'.ptr_eq_oracle = st.ptr_eq_oracle ∧
    ∀oracle. evaluate_dec_list (st with ptr_eq_oracle := oracle) env ds =
      (st' with ptr_eq_oracle := oracle,res) -/
theorem evaluate_dec_list_no_ptr_eq {φ : Type} :
    ∀ (st : state φ) env ds st' res,
      EVERY no_ptr_eq_dec ds ∧ evaluate_dec_list st env ds = (st', res) →
      st'.ptr_eq_oracle = st.ptr_eq_oracle ∧
      ∀ oracle, evaluate_dec_list { st with ptr_eq_oracle := oracle } env ds =
        ({ st' with ptr_eq_oracle := oracle }, res) := by
  intro s env ds
  induction s, env, ds using evaluate_dec_list.induct
  all_goals
    intro t z ⟨hc,h⟩
    rw [evaluate_dec_list] at h
    conv => rhs; intro po; lhs; rw [evaluate_dec_list]
  case case2 s env d e ds u A ha w r hb ia ib =>
    simp only [ha,hb] at h
    injection h with e1 e2
    subst t z
    simp only [EVERY, and_true, no_ptr_eq_dec, ← everyMem] at hc
    obtain ⟨sa,a1⟩ := ia _ _ ⟨by simpa [EVERY] using hc.1,ha⟩
    obtain ⟨sb,b1⟩ := ib _ _ ⟨by simpa [EVERY] using hc.2,hb⟩
    refine ⟨sb.trans sa,?_⟩
    intro po
    simp only [a1,b1]
  case case3 s env d e ds u err ha ia =>
    simp only [ha] at h
    injection h with e1 e2
    subst t z
    simp only [EVERY, and_true, no_ptr_eq_dec, ← everyMem] at hc
    obtain ⟨sa,a1⟩ := ia _ _ ⟨by simpa [EVERY] using hc.1,ha⟩
    refine ⟨sa,?_⟩
    intro po
    simp only [a1]
  case case4 s env a pat e hd u x ha =>
    simp only [ha,hd,if_true] at h
    injection h with e1 e2
    subst t z
    simp only [EVERY, and_true, no_ptr_eq_dec, ← everyMem] at hc
    obtain ⟨sa,a1⟩ := evaluate_no_ptr_eq.1 s env [e] _ _ ⟨by simpa [EVERY] using hc,ha⟩
    refine ⟨sa,?_⟩
    intro po
    simp only [hd,if_true,a1]
  case case5 s env a pat e hd u err ha =>
    simp only [ha,hd,if_true] at h
    injection h with e1 e2
    subst t z
    simp only [EVERY, and_true, no_ptr_eq_dec, ← everyMem] at hc
    obtain ⟨sa,a1⟩ := evaluate_no_ptr_eq.1 s env [e] _ _ ⟨by simpa [EVERY] using hc,ha⟩
    refine ⟨sa,?_⟩
    intro po
    simp only [hd,if_true,a1]
  case case16 s env m ds u r ha ia =>
    simp only [ha] at h
    injection h with e1 e2
    subst t z
    simp only [EVERY, and_true, no_ptr_eq_dec, ← everyMem] at hc
    obtain ⟨sa,a1⟩ := ia _ _ ⟨hc,ha⟩
    refine ⟨sa,?_⟩
    intro po
    simp only [a1]
  case case17 s env l ds u A ha ia ib =>
    simp only [ha] at h
    simp only [EVERY, and_true, no_ptr_eq_dec, ← everyMem] at hc
    obtain ⟨sa,a1⟩ := ia _ _ ⟨hc.1,ha⟩
    obtain ⟨sb,b1⟩ := ib _ _ ⟨hc.2,h⟩
    refine ⟨sb.trans sa,?_⟩
    intro po
    simp only [a1,b1]
  case case18 s env l ds u err ha ia =>
    simp only [ha] at h
    injection h with e1 e2
    subst t z
    simp only [EVERY, and_true, no_ptr_eq_dec, ← everyMem] at hc
    obtain ⟨sa,a1⟩ := ia _ _ ⟨hc.1,ha⟩
    refine ⟨sa,?_⟩
    intro po
    simp only [a1]
  all_goals
    try simp only [*] at h ⊢
    repeat' (split at h <;> try contradiction)
    all_goals
      injection h with e1 e2
      subst t z
      
      try simp only [*]
      all_goals simp

/- HOL4: ∀(st:'ffi state) env ds st' res.
    EVERY no_ptr_eq_dec ds ∧ evaluate_decs st env ds = (st',res) ⇒
    st'.ptr_eq_oracle = st.ptr_eq_oracle ∧
    ∀oracle. evaluate_decs (st with ptr_eq_oracle := oracle) env ds =
      (st' with ptr_eq_oracle := oracle,res) -/
theorem evaluate_decs_no_ptr_eq {φ : Type} :
    ∀ (st : state φ) env ds st' res,
      EVERY no_ptr_eq_dec ds ∧ evaluate_decs st env ds = (st', res) →
      st'.ptr_eq_oracle = st.ptr_eq_oracle ∧
      ∀ oracle, evaluate_decs { st with ptr_eq_oracle := oracle } env ds =
        ({ st' with ptr_eq_oracle := oracle }, res) := by
  apply evaluate_decs_ind
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro s env t r h
    rw [evaluate_decs] at h
    cases h.2
    exact ⟨rfl,fun _ => by rw [evaluate_decs]⟩
  · rintro s env d e ds ⟨ib,ia⟩ t z ⟨hc,h⟩
    rw [EVERY] at hc
    rw [evaluate_decs, Aux.fix_clock_eval_decs] at h
    split at h
    · rename_i u a ha
      split at h
      rename_i w r hb
      injection h with e1 e2
      subst t z
      obtain ⟨sa,fa⟩ := ia _ _ ⟨by simpa [EVERY] using hc.1,ha⟩
      obtain ⟨sb,fb⟩ := ib _ _ ha _ _ ⟨hc.2,hb⟩
      refine ⟨sb.trans sa,?_⟩
      intro po
      rw [evaluate_decs,Aux.fix_clock_eval_decs,fa]
      simp only [fb]
    · rename_i u a ha
      injection h with e1 e2
      subst t z
      obtain ⟨sa,fa⟩ := ia _ _ ⟨by simpa [EVERY] using hc.1,ha⟩
      exact ⟨sa,fun po => by rw [evaluate_decs,Aux.fix_clock_eval_decs,fa]⟩
  · rintro s env l p e t z ⟨hc,h⟩
    simp only [EVERY,and_true,no_ptr_eq_dec] at hc
    rw [evaluate_decs] at h
    split at h
    · rename_i hd
      split at h <;> rename_i u x ha <;> injection h with e1 e2 <;> subst t z
      all_goals
        obtain ⟨sa,fa⟩ := evaluate_no_ptr_eq.1 _ _ _ _ _ ⟨by simpa [EVERY] using hc,ha⟩
        exact ⟨sa,fun po => by rw [evaluate_decs,if_pos hd,fa]⟩
    · rename_i hd
      injection h with e1 e2
      subst t z
      exact ⟨rfl, fun _ => by rw [evaluate_decs,if_neg hd]⟩
  rotate_left 6
  · rintro s env m ds ih t z ⟨hc,h⟩
    rw [evaluate_decs] at h
    split at h
    rename_i u r ha
    injection h with e1 e2
    subst t z
    obtain ⟨sa,fa⟩ := ih _ _ ⟨by simpa [EVERY,no_ptr_eq_dec,everyMem] using hc,ha⟩
    exact ⟨sa,fun _ => by rw [evaluate_decs,fa]⟩
  · rintro s env l ds ⟨ib,ia⟩ t z ⟨hc,h⟩
    simp only [EVERY,and_true,no_ptr_eq_dec,← everyMem] at hc
    rw [evaluate_decs,Aux.fix_clock_eval_decs] at h
    split at h
    · rename_i u a ha
      obtain ⟨sa,fa⟩ := ia _ _ ⟨hc.1,ha⟩
      obtain ⟨sb,fb⟩ := ib _ _ ha _ _ ⟨hc.2,h⟩
      exact ⟨sb.trans sa,fun po => by rw [evaluate_decs,Aux.fix_clock_eval_decs,fa]; exact fb po⟩
    · rename_i u a ha
      injection h with e1 e2
      subst t z
      obtain ⟨sa,fa⟩ := ia _ _ ⟨hc.1,ha⟩
      exact ⟨sa,fun _ => by rw [evaluate_decs,Aux.fix_clock_eval_decs,fa]⟩
  all_goals
    intros
    rename_i h
    obtain ⟨_,he⟩ := h
    rw [evaluate_decs] at he
    repeat' split at he
    all_goals
      cases he
      refine ⟨rfl,?_⟩
      intro po
      rw [evaluate_decs] <;> simp only [*, if_true, if_false, true_and]

/- HOL4: ∀env_c xs ys x.
    check_cons_dec_list env_c xs = SOME x ∧ isPREFIX ys xs ⇒
    ∃y. check_cons_dec_list env_c ys = SOME y -/
theorem check_cons_dec_list_isPREFIX :
    ∀ env_c xs ys x, check_cons_dec_list env_c xs = some x ∧ isPREFIX ys xs →
      ∃ y, check_cons_dec_list env_c ys = some y := by
  intro c xs ys
  induction ys generalizing c xs with
  | nil => exact fun _ _ => ⟨_,by rw [check_cons_dec_list]⟩
  | cons d ds ih =>
    rintro x ⟨h,hp⟩
    cases xs with
    | nil => simp [isPREFIX] at hp
    | cons e es =>
      rw [isPREFIX] at hp
      obtain ⟨rfl,hp⟩ := hp
      rw [check_cons_dec_list] at h ⊢
      cases he : check_cons_dec c d with
      | none => simp [he] at h
      | some a =>
        cases hs : check_cons_dec_list (nsAppend a c) es with
        | none => simp [he,hs] at h
        | some b =>
          obtain ⟨t,ht⟩ := ih _ _ _ ⟨hs,hp⟩
          simp [ht]

/- HOL4: check_cons_dec_list env_c [d] = check_cons_dec env_c d -/
theorem check_cons_dec_list_sing (env_c : env_ctor) (d : dec) :
    check_cons_dec_list env_c [d] = check_cons_dec env_c d := by
  rw [check_cons_dec_list]
  cases check_cons_dec env_c d <;> simp [check_cons_dec_list, (namespaceProps.nsAppend_nsEmpty _).2]

/- HOL4: ∀x. con_check_eqv x x -/
end evaluate_dec

namespace Aux.M5PartB
open HOL mlstring ast «namespace» semanticPrimitives evaluate_dec

theorem arityMap (xs ys : List (mlstring × Nat × stamp)) :
    LIST_REL (fun a b => a.1 = b.1 ∧ a.2.1 = b.2.1) xs ys ↔
      xs.map (fun p => (p.1,p.2.1)) = ys.map (fun p => (p.1,p.2.1)) := by
  induction xs generalizing ys <;> cases ys <;> simp_all [LIST_REL]

theorem ctorMap (x y : env_ctor) : con_check_eqv x y ↔ nsMap Prod.fst x = nsMap Prod.fst y := by
  cases x with
  | Bind a b =>
    cases y with
    | Bind c d =>
      rw [con_check_eqv, nsMap, nsMap, arityMap]
      simp only [«namespace».Bind.injEq, and_congr_right_iff]
      intro _
      constructor
      · rintro ⟨hl,he⟩
        apply List.ext_getElem
        · simpa using hl
        intro i hi hj
        simp only [List.length_map] at hi hj
        obtain ⟨e,h⟩ := he i hi hj
        simp only [List.getElem_map, e, (ctorMap _ _).mp h]
      · intro e
        refine ⟨by simpa using congrArg List.length e, ?_⟩
        intro i hi hj
        have h := List.getElem_of_eq e (by simpa using hi : i < _)
        simp only [List.getElem_map, Prod.mk.injEq] at h
        exact ⟨h.1,(ctorMap _ _).mpr h.2⟩
termination_by sizeOf x
decreasing_by
  all_goals
    have hbi : i < b.length := by simpa using hi
    have g := List.sizeOf_lt_of_mem (List.getElem_mem hbi)
    have z : ∀ p : mlstring × env_ctor, sizeOf p.2 < sizeOf p := by rintro ⟨_,_⟩; simp; omega
    exact Nat.lt_trans (z _) (Nat.lt_trans g (by simp; omega))

end Aux.M5PartB

namespace evaluate_dec
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps
open Aux.M5PartB namespaceProps

theorem con_check_eqv_refl :
    ∀ x, con_check_eqv x x := by
  exact fun x => (ctorMap x x).mpr rfl

/- HOL4: con_check_eqv x1 y1 ∧ con_check_eqv x2 y2 ⇒
  con_check_eqv (nsAppend x1 x2) (nsAppend y1 y2) -/
theorem con_check_eqv_nsAppend (x1 y1 x2 y2 : env_ctor) :
    con_check_eqv x1 y1 ∧ con_check_eqv x2 y2 →
      con_check_eqv (nsAppend x1 x2) (nsAppend y1 y2) := by
  simp only [ctorMap, nsMap_nsAppend]
  rintro ⟨e,f⟩
  rw [e,f]

/- HOL4: ∀xs ys.
    LIST_REL (λ(a,x) (b,y). a = b ∧ con_check_eqv x y) xs ys ⇒
    ∀k y. ALOOKUP ys k = SOME y ⇒
      ∃x. ALOOKUP xs k = SOME x ∧ con_check_eqv x y -/
theorem con_check_eqv_alookup {α : Type} :
    ∀ xs ys : List (α × env_ctor),
      LIST_REL (fun (a, x) (b, y) => a = b ∧ con_check_eqv x y) xs ys →
      ∀ k y, ALOOKUP ys k = some y → ∃ x, ALOOKUP xs k = some x ∧ con_check_eqv x y := by
  intro xs
  induction xs with
  | nil => intro ys; cases ys <;> simp [LIST_REL, ALOOKUP]
  | cons a xs ih =>
    intro ys
    cases ys with
    | nil => simp [LIST_REL]
    | cons b ys =>
      rcases a with ⟨i,x⟩
      rcases b with ⟨j,y⟩
      rw [LIST_REL]
      rintro ⟨⟨rfl,h⟩,t⟩ k z hz
      by_cases e : i = k
      · simp [ALOOKUP,e] at hz ⊢
        exact hz ▸ h
      · simp [ALOOKUP,e] at hz ⊢
        exact ih ys t k z hz

/- HOL4: ∀path x y opened_y.
    con_check_eqv x y ∧ nsLookupMod y path = SOME opened_y ⇒
    ∃opened_x.
      nsLookupMod x path = SOME opened_x ∧
      con_check_eqv opened_x opened_y -/
theorem con_check_eqv_nsLookupMod :
    ∀ path x y opened_y, con_check_eqv x y ∧ nsLookupMod y path = some opened_y →
      ∃ opened_x, nsLookupMod x path = some opened_x ∧ con_check_eqv opened_x opened_y := by
  rintro path x y z ⟨h,hz⟩
  have e := congrArg (fun n => nsLookupMod n path) ((ctorMap _ _).mp h)
  simp only [nsLookupMod_nsMap,hz] at e
  cases g : nsLookupMod x path <;> simp [g,OPTION_MAP,ctorMap] at e ⊢
  exact e

/- HOL4: ∀path x y opened_y.
    con_check_eqv x y ∧ nsOpen path y = SOME opened_y ⇒
    ∃opened_x.
      nsOpen path x = SOME opened_x ∧
      con_check_eqv opened_x opened_y -/
theorem con_check_eqv_nsOpen :
    ∀ path x y opened_y, con_check_eqv x y ∧ nsOpen path y = some opened_y →
      ∃ opened_x, nsOpen path x = some opened_x ∧ con_check_eqv opened_x opened_y := by
  intro path x y z
  unfold nsOpen
  split
  · simp
  · exact con_check_eqv_nsLookupMod _ _ _ _

/- HOL4: ∀x y. con_check_eqv x y ⇒ nsMap FST x = nsMap FST y -/
theorem con_check_eqv_nsMap :
    ∀ x y, con_check_eqv x y → nsMap Prod.fst x = nsMap Prod.fst y := by
  exact fun x y => (ctorMap x y).mp

/- HOL4: con_check_eqv env2 env1 ⇒
  check_exp_constructors env1 e = check_exp_constructors env2 e -/
theorem con_check_eqv_switch (env2 env1 : env_ctor) (e : exp) :
    con_check_eqv env2 env1 → (check_exp_constructors env1 e ↔ check_exp_constructors env2 e) := by
  intro h
  apply check_exp_constructors_nsAll2
  have sub (a b : env_ctor) (he : nsMap Prod.fst a = nsMap Prod.fst b) :
      nsSub (fun _ x y => x.1 = y.1) a b := by
    constructor
    · intro k x hx
      have e := congrArg (fun n => nsLookup n k) he
      simp only [nsLookup_nsMap,hx] at e
      cases g : nsLookup b k <;> simp [g,OPTION_MAP] at e ⊢
      exact e
    · intro path hp
      have e := congrArg (fun n => nsLookupMod n path) he
      simp only [nsLookupMod_nsMap,hp] at e
      cases g : nsLookupMod a path <;> simp [g,OPTION_MAP] at e ⊢
  have he := con_check_eqv_nsMap _ _ h
  refine ⟨sub _ _ he.symm,?_,(sub _ _ he).2⟩
  intro k x hx
  obtain ⟨y,hy,eq⟩ := (sub _ _ he).1 k x hx
  exact ⟨y,hy,eq.symm⟩

/- HOL4: ∀m n. con_check_eqv (build_tdefs m tds) (build_tdefs n tds) -/
theorem con_check_eqv_build_tdefs (tds : List (List tvarN × mlstring × List (mlstring × List ast_t))) :
    ∀ m n, con_check_eqv (build_tdefs m tds) (build_tdefs n tds) := by
  induction tds with
  | nil => exact fun _ _ => con_check_eqv_refl _
  | cons t ts ih =>
    rcases t with ⟨_,_,cs⟩
    intro m n
    rw [build_tdefs, build_tdefs]
    refine con_check_eqv_nsAppend _ _ _ _ ⟨ih _ _,?_⟩
    have eq (f g : Nat → (mlstring × List ast_t) → mlstring × Nat × stamp)
        (h : ∀ i x, ((f i x).1,(f i x).2.1) = ((g i x).1,(g i x).2.1)) :
        (MAPi f cs).map (fun x => (x.1,x.2.1)) = (MAPi g cs).map (fun x => (x.1,x.2.1)) := by
      induction cs generalizing f g with
      | nil => rfl
      | cons a l ih =>
        simp only [MAPi, List.map_cons, h]
        exact congrArg _ (ih _ _ (fun i => h (i+1)))
    simp only [ctorMap, alist_to_ns, nsMap, REVERSE, List.map_reverse, «namespace».Bind.injEq]
    exact ⟨congrArg List.reverse (eq _ _ (by intros; rfl)),trivial⟩

/- HOL4: ∀(st:'ffi semanticPrimitives$state) env ds st1 res.
    IS_SOME (check_cons_dec_list env.c ds)
    ⇒
    evaluate_dec_list st env ds = evaluate_decs st env ds -/
end evaluate_dec

namespace Aux.M5PartB
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps
open evaluate_dec namespaceProps

theorem checkParts {c k : env_ctor} {d : dec} {ds : List dec}
    (h : check_cons_dec_list c (d :: ds) = some k) :
    ∃ a b, check_cons_dec_list c [d] = some a ∧ check_cons_dec_list (nsAppend a c) ds = some b ∧ k = nsAppend b a := by
  rw [check_cons_dec_list] at h
  simp only [check_cons_dec_list_sing]
  cases hd : check_cons_dec c d with
  | none => simp [hd] at h
  | some a =>
    cases hs : check_cons_dec_list (nsAppend a c) ds with
    | none => simp [hd,hs] at h
    | some b =>
      simp [hd,hs] at h
      exact ⟨a,b,rfl,hs,h.symm⟩

theorem checked {φ : Type} (s : state φ) (env : sem_env v) (ds : List dec) :
    ∀ c k, con_check_eqv c env.c → check_cons_dec_list c ds = some k →
      evaluate_dec_list s env ds = evaluate_decs s env ds ∧
      ∀ t a, evaluate_dec_list s env ds = (t,Rval a) → con_check_eqv k a.c := by
  induction s, env, ds using evaluate_dec_list.induct
  all_goals intro c k eq chk
  case case2 s e d f ds u a h w r g ia ib =>
    obtain ⟨x,y,hx,hy,rfl⟩ := checkParts chk
    obtain ⟨ha,qa⟩ := ia _ _ eq hx
    have ca := qa _ _ h
    obtain ⟨hb,qb⟩ := ib _ _ (con_check_eqv_nsAppend _ _ _ _ ⟨ca,eq⟩) hy
    rw [evaluate_dec_list,evaluate_decs,Aux.fix_clock_eval_decs,← ha,h]
    simp only [← hb,g]
    refine ⟨trivial,?_⟩
    cases r with
    | Rerr => simp [combine_dec_result]
    | Rval b =>
      intro t z hz
      simp [combine_dec_result] at hz
      rw [← hz.2]
      exact con_check_eqv_nsAppend _ _ _ _ ⟨qb _ _ g,ca⟩
  case case3 s e d f ds u err h ia =>
    obtain ⟨x,y,hx,_,_⟩ := checkParts chk
    rw [evaluate_dec_list,evaluate_decs,Aux.fix_clock_eval_decs,← (ia _ _ eq hx).1,h]
    simp
  case case1 =>
    rw [check_cons_dec_list] at chk
    cases chk
    rw [evaluate_dec_list,evaluate_decs]
    simp [con_check_eqv_refl]
  all_goals rw [check_cons_dec_list_sing,check_cons_dec] at chk
  case case16 s e m ds t r h ih =>
    obtain ⟨d,hd,rfl⟩ := Option.map_eq_some_iff.mp chk
    obtain ⟨he,hc⟩ := ih _ _ eq hd
    rw [evaluate_dec_list,evaluate_decs,← he,h]
    refine ⟨rfl,?_⟩
    cases r with
    | Rerr => simp
    | Rval a =>
      intro u b hb
      cases hb
      rw [ctorMap]
      dsimp only
      rw [← nsLift_nsMap,← nsLift_nsMap,con_check_eqv_nsMap _ _ (hc _ _ h)]
  case case17 s e l ds u a h ia ib =>
    obtain ⟨d,hd,hk⟩ := Option.bind_eq_some_iff.mp chk
    obtain ⟨he,hc⟩ := ia _ _ eq hd
    rw [evaluate_dec_list,evaluate_decs,Aux.fix_clock_eval_decs,← he,h]
    exact ib _ _ (con_check_eqv_nsAppend _ _ _ _ ⟨hc _ _ h,eq⟩) hk
  case case18 s e l ds u err h ia =>
    obtain ⟨d,hd,_⟩ := Option.bind_eq_some_iff.mp chk
    rw [evaluate_dec_list,evaluate_decs,Aux.fix_clock_eval_decs,← (ia _ _ eq hd).1,h]
    simp
  case case7 s e l fs =>
    split at chk <;> try contradiction
    rename_i hf
    cases chk
    have hc : EVERY (fun (_f,_n,z) => check_exp_constructors e.c z) fs := by
      rw [everyMem] at hf ⊢
      rintro ⟨f,n,z⟩ h
      exact (con_check_eqv_switch _ _ _ eq).mpr (hf _ h)
    rw [evaluate_dec_list,evaluate_decs]
    simp only [hc,and_true]
    refine ⟨trivial,?_⟩
    intro t a ha
    split at ha <;> cases ha
    exact con_check_eqv_refl _
  case case14 s e l path h =>
    rw [evaluate_dec_list,evaluate_decs,h]
    simp
  case case15 s e l path a h =>
    rw [evaluate_dec_list,evaluate_decs,h]
    unfold open_dec_env at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i b hb
    cases h
    have em := congrArg (OPTION_MAP (nsMap Prod.fst)) chk
    rw [← nsOpen_nsMap,con_check_eqv_nsMap _ _ eq,nsOpen_nsMap,hb] at em
    refine ⟨rfl,?_⟩
    intro u a h
    cases h
    exact (ctorMap _ _).mpr (Option.some.inj em.symm)
  case case4 s e l pat x hd u vs h =>
    split at chk <;> try contradiction
    rename_i hx
    cases chk
    have hc := (con_check_eqv_switch _ _ _ eq).mpr hx
    rw [evaluate_dec_list,evaluate_decs,if_pos hd,if_pos ⟨hd,hc⟩,h]
    refine ⟨rfl,?_⟩
    intro t a ha
    dsimp only at ha
    split at ha <;> cases ha
    exact con_check_eqv_refl _
  case case5 s e l pat x hd u err h =>
    split at chk <;> try contradiction
    rename_i hx
    have hc := (con_check_eqv_switch _ _ _ eq).mpr hx
    rw [evaluate_dec_list,evaluate_decs,if_pos hd,if_pos ⟨hd,hc⟩,h]
    simp
  case case6 s e l pat x hd =>
    rw [evaluate_dec_list,evaluate_decs,if_neg hd,if_neg (fun h => hd h.1)]
    simp
  all_goals
    cases chk
    rw [evaluate_dec_list,evaluate_decs]
    refine ⟨rfl,?_⟩
    intro t a h
    try split at h
    all_goals cases h
    all_goals first | exact con_check_eqv_refl _ | exact con_check_eqv_build_tdefs _ _ _ | (simp [ctorMap, nsSing, nsMap, LENGTH, alist_to_ns])

end Aux.M5PartB

namespace evaluate_dec
open HOL mlstring ast «namespace» ffi semanticPrimitives evaluate semanticPrimitivesProps evaluateProps
open Aux.M5PartB namespaceProps

theorem evaluate_dec_list_eq_evaluate_decs {φ α β : Type} :
    ∀ (st : state φ) (env : sem_env v) ds (_st1 : α) (_res : β),
      IS_SOME (check_cons_dec_list env.c ds) →
      evaluate_dec_list st env ds = evaluate_decs st env ds := by
  intro s e ds _ _ hc
  cases h : check_cons_dec_list e.c ds with
  | none => simp [h,IS_SOME] at hc
  | some k => exact (checked s e ds _ k (con_check_eqv_refl _) h).1

/- HOL4: ∀s env decs s1 res.
    evaluate_dec_list s env decs = (s1,res) ∧
    res ≠ Rerr (Rabort Rtimeout_error) ⇒
    ∀ck. ∃ck1.
           evaluate_dec_list (s with clock := ck1) env decs =
           (s1 with clock := ck,res) -/
theorem evaluate_dec_list_set_clock {φ : Type} :
    ∀ (s : state φ) env decs s1 res,
      evaluate_dec_list s env decs = (s1, res) ∧ res ≠ Rerr (Rabort Rtimeout_error) →
      ∀ ck, ∃ ck1, evaluate_dec_list { s with clock := ck1 } env decs =
        ({ s1 with clock := ck }, res) := by
  intro s env ds
  induction s, env, ds using evaluate_dec_list.induct
  all_goals
    intro t z ⟨h,hn⟩ k
    rw [evaluate_dec_list] at h
    conv => arg 1; ext; lhs; rw [evaluate_dec_list]
  case case2 s env d e ds u A ha w r hb ia ib =>
    simp only [ha,hb] at h
    injection h with e1 e2
    subst t z
    have nr : r ≠ Rerr (Rabort Rtimeout_error) := by intro e; subst r; exact hn rfl
    obtain ⟨j,b1⟩ := ib _ _ ⟨hb,nr⟩ k
    obtain ⟨i,a1⟩ := ia _ _ ⟨ha,by simp⟩ j
    refine ⟨i,?_⟩
    simp only [a1,b1]
  case case3 s env d e ds u err ha ia =>
    simp only [ha] at h
    injection h with e1 e2
    subst t z
    obtain ⟨i,a1⟩ := ia _ _ ⟨ha,hn⟩ k
    refine ⟨i,?_⟩
    simp only [a1]
  case case4 s env a pat e hd u x ha =>
    simp only [ha,hd,if_true] at h
    injection h with e1 e2
    subst t z
    obtain ⟨i,a1⟩ := evaluate_set_clock s env [e] _ _ ⟨ha,by simp⟩ k
    refine ⟨i,?_⟩
    simp only [hd,if_true,a1]
  case case5 s env a pat e hd u err ha =>
    simp only [ha,hd,if_true] at h
    injection h with e1 e2
    subst t z
    obtain ⟨i,a1⟩ := evaluate_set_clock s env [e] _ _ ⟨ha,by simpa using hn⟩ k
    refine ⟨i,?_⟩
    simp only [hd,if_true,a1]
  case case16 s env m ds u r ha ia =>
    simp only [ha] at h
    injection h with e1 e2
    subst t z
    have nr : r ≠ Rerr (Rabort Rtimeout_error) := by intro e; subst r; exact hn rfl
    obtain ⟨i,a1⟩ := ia _ _ ⟨ha,nr⟩ k
    refine ⟨i,?_⟩
    simp only [a1]
  case case17 s env l ds u A ha ia ib =>
    simp only [ha] at h
    obtain ⟨j,b1⟩ := ib _ _ ⟨h,hn⟩ k
    obtain ⟨i,a1⟩ := ia _ _ ⟨ha,by simp⟩ j
    refine ⟨i,?_⟩
    simp only [a1,b1]
  case case18 s env l ds u err ha ia =>
    simp only [ha] at h
    injection h with e1 e2
    subst t z
    obtain ⟨i,a1⟩ := ia _ _ ⟨ha,hn⟩ k
    refine ⟨i,?_⟩
    simp only [a1]
  all_goals
    try simp only [*] at h ⊢
    repeat' (split at h <;> try contradiction)
    all_goals
      injection h with e1 e2
      subst t z
      
      try simp only [*]
      all_goals exact ⟨k,rfl⟩

/- HOL4: ∀s env d ds.
    evaluate_dec_list s env (d::ds) =
    case evaluate_dec_list s env [d] of
    | (s1,Rval env1) =>
        (case evaluate_dec_list s1 (env1 +++ env) ds of
           (s2,r) => (s2,combine_dec_result env1 r))
    | (s1,Rerr v7) => (s1,Rerr v7) -/
theorem evaluate_dec_list_cons {φ : Type} :
    ∀ (s : state φ) env d ds,
      evaluate_dec_list s env (d :: ds) =
        (match evaluate_dec_list s env [d] with
         | (s1, Rval env1) =>
           match evaluate_dec_list s1 (env1 +++ env) ds with
           | (s2, r) => (s2, combine_dec_result env1 r)
         | (s1, Rerr v7) => (s1, Rerr v7)) := by
  intro s env d ds
  cases ds with
  | cons d' ds => rw [evaluate_dec_list]
  | nil =>
    generalize evaluate_dec_list s env [d] = r
    rcases r with ⟨t,a|a⟩
    · simp [evaluate_dec_list,combine_dec_result,(nsAppend_nsEmpty _).2]
    · rfl

/- HOL4: ∀s env xs ds.
    evaluate_dec_list s env (xs ++ ds) =
    case evaluate_dec_list s env xs of
    | (s1,Rval env1) =>
        (case evaluate_dec_list s1 (env1 +++ env) ds of
           (s2,r) => (s2,combine_dec_result env1 r))
    | (s1,Rerr v7) => (s1,Rerr v7) -/
theorem evaluate_dec_list_append {φ : Type} :
    ∀ (s : state φ) env xs ds,
      evaluate_dec_list s env (xs ++ ds) =
        (match evaluate_dec_list s env xs with
         | (s1, Rval env1) =>
           match evaluate_dec_list s1 (env1 +++ env) ds with
           | (s2, r) => (s2, combine_dec_result env1 r)
         | (s1, Rerr v7) => (s1, Rerr v7)) := by
  intro s env xs
  induction xs generalizing s env with
  | nil =>
    intro ds
    simp only [List.nil_append,evaluate_dec_list,extend_dec_env,(nsAppend_nsEmpty _).2]
    generalize evaluate_dec_list s env ds = r
    rcases r with ⟨_,a|a⟩ <;> simp [combine_dec_result,(nsAppend_nsEmpty _).1]
  | cons d xs ih =>
    intro ds
    rw [List.cons_append, evaluate_dec_list_cons, evaluate_dec_list_cons s env d xs]
    generalize evaluate_dec_list s env [d] = r
    rcases r with ⟨t,a|a⟩
    · dsimp only
      rw [ih]
      generalize evaluate_dec_list t (a +++ env) xs = r
      rcases r with ⟨u,b|b⟩
      · simp only [combine_dec_result,extend_dec_env,nsAppend_assoc]
        generalize (evaluate_dec_list u _ ds).2 = r
        cases r <;> simp [nsAppend_assoc]
      · rfl
    · rfl

/- HOL4: ∀s e p s' r extra.
    evaluate_dec_list s e p = (s',r) ∧ r ≠ Rerr (Rabort Rtimeout_error) ⇒
    evaluate_dec_list (s with clock := s.clock + extra) e p =
    (s' with clock := s'.clock + extra,r) -/
theorem evaluate_dec_list_add_to_clock {φ : Type} :
    ∀ (s : state φ) e p s' r extra,
      evaluate_dec_list s e p = (s', r) ∧ r ≠ Rerr (Rabort Rtimeout_error) →
      evaluate_dec_list { s with clock := s.clock + extra } e p =
        ({ s' with clock := s'.clock + extra }, r) := by
  intro s env ds
  induction s, env, ds using evaluate_dec_list.induct
  all_goals
    intro t z k ⟨h,hn⟩
    rw [evaluate_dec_list] at h ⊢
  case case2 s env d e ds u A ha w r hb ia ib =>
    simp only [ha,hb] at h
    injection h with e1 e2
    subst t z
    have nr : r ≠ Rerr (Rabort Rtimeout_error) := by intro e; subst r; exact hn rfl
    have a1 := ia _ _ k ⟨ha,by simp⟩
    have b1 := ib _ _ k ⟨hb,nr⟩
    simp only [a1,b1]
  case case3 s env d e ds u err ha ia =>
    simp only [ha] at h
    injection h with e1 e2
    subst t z
    have a1 := ia _ _ k ⟨ha,hn⟩
    simp only [a1]
  case case4 s env a pat e hd u x ha =>
    simp only [ha,hd,if_true] at h
    injection h with e1 e2
    subst t z
    have a1 := evaluate_add_to_clock s env [e] _ _ k ⟨ha,by simp⟩
    simp only [hd,if_true,a1]
  case case5 s env a pat e hd u err ha =>
    simp only [ha,hd,if_true] at h
    injection h with e1 e2
    subst t z
    have a1 := evaluate_add_to_clock s env [e] _ _ k ⟨ha,by simpa using hn⟩
    simp only [hd,if_true,a1]
  case case16 s env m ds u r ha ia =>
    simp only [ha] at h
    injection h with e1 e2
    subst t z
    have nr : r ≠ Rerr (Rabort Rtimeout_error) := by intro e; subst r; exact hn rfl
    have a1 := ia _ _ k ⟨ha,nr⟩
    simp only [a1]
  case case17 s env l ds u A ha ia ib =>
    simp only [ha] at h
    have a1 := ia _ _ k ⟨ha,by simp⟩
    have b1 := ib _ _ k ⟨h,hn⟩
    simp only [a1,b1]
  case case18 s env l ds u err ha ia =>
    simp only [ha] at h
    injection h with e1 e2
    subst t z
    have a1 := ia _ _ k ⟨ha,hn⟩
    simp only [a1]
  all_goals
    try simp only [*] at h ⊢
    repeat' (split at h <;> try contradiction)
    all_goals
      injection h with e1 e2
      subst t z
      
      try simp only [*]
      all_goals rfl

/- HOL4: ∀s env decs s' res.
    evaluate_dec_list s env decs = (s',res) ∧ s.eval_state = NONE ∧
    res ≠ Rerr (Rabort Rtype_error) ⇒
    s'.eval_state = NONE ∧
    evaluate_dec_list (s with eval_state := es) env decs =
    (s' with eval_state := es,res) -/
theorem eval_dec_list_no_eval_simulation {φ : Type} (es : Option source_eval_state) :
    ∀ (s : state φ) env decs s' res,
      evaluate_dec_list s env decs = (s', res) ∧ s.eval_state = none ∧
        res ≠ Rerr (Rabort Rtype_error) →
      s'.eval_state = none ∧
      evaluate_dec_list { s with eval_state := es } env decs = ({ s' with eval_state := es }, res) := by
  intro s env ds
  induction s, env, ds using evaluate_dec_list.induct
  all_goals
    intro t z ⟨h,hs,hn⟩
    rw [evaluate_dec_list] at h ⊢
  case case2 s env d e ds u A ha w r hb ia ib =>
    simp only [ha,hb] at h
    injection h with e1 e2
    subst t z
    have nr : r ≠ Rerr (Rabort Rtype_error) := by intro e; subst r; exact hn rfl
    obtain ⟨sa,a1⟩ := ia _ _ ⟨ha,hs,by simp⟩
    obtain ⟨sb,b1⟩ := ib _ _ ⟨hb,sa,nr⟩
    refine ⟨sb,?_⟩
    simp only [a1,b1]
  case case3 s env d e ds u err ha ia =>
    simp only [ha] at h
    injection h with e1 e2
    subst t z
    obtain ⟨sa,a1⟩ := ia _ _ ⟨ha,hs,hn⟩
    refine ⟨sa,?_⟩
    simp only [a1]
  case case4 s env a pat e hd u x ha =>
    simp only [ha,hd,if_true] at h
    injection h with e1 e2
    subst t z
    obtain ⟨sa,a1⟩ := (eval_no_eval_simulation es).1 s env [e] _ _ ⟨ha,hs,by simp⟩
    refine ⟨sa,?_⟩
    simp only [hd,if_true,a1]
  case case5 s env a pat e hd u err ha =>
    simp only [ha,hd,if_true] at h
    injection h with e1 e2
    subst t z
    obtain ⟨sa,a1⟩ := (eval_no_eval_simulation es).1 s env [e] _ _ ⟨ha,hs,by simpa using hn⟩
    refine ⟨sa,?_⟩
    simp only [hd,if_true,a1]
  case case16 s env m ds u r ha ia =>
    simp only [ha] at h
    injection h with e1 e2
    subst t z
    have nr : r ≠ Rerr (Rabort Rtype_error) := by intro e; subst r; exact hn rfl
    obtain ⟨sa,a1⟩ := ia _ _ ⟨ha,hs,nr⟩
    refine ⟨sa,?_⟩
    simp only [a1]
  case case17 s env l ds u A ha ia ib =>
    simp only [ha] at h
    obtain ⟨sa,a1⟩ := ia _ _ ⟨ha,hs,by simp⟩
    obtain ⟨sb,b1⟩ := ib _ _ ⟨h,sa,hn⟩
    refine ⟨sb,?_⟩
    simp only [a1,b1]
  case case18 s env l ds u err ha ia =>
    simp only [ha] at h
    injection h with e1 e2
    subst t z
    obtain ⟨sa,a1⟩ := ia _ _ ⟨ha,hs,hn⟩
    refine ⟨sa,?_⟩
    simp only [a1]
  all_goals
    try simp only [*] at h ⊢
    repeat' (split at h <;> try contradiction)
    all_goals
      injection h with e1 e2
      subst t z
      try simp [declare_env,hs] at *
      try simp only [*]
      all_goals exact ⟨hs,rfl⟩

/- HOL4: ∀s e p s' r. evaluate_dec_list s e p = (s',r) ⇒ RTC call_FFI_rel s.ffi s'.ffi -/
theorem evaluate_dec_list_call_FFI_rel_imp {φ : Type} :
    ∀ (s : state φ) e p s' r, evaluate_dec_list s e p = (s', r) → RTC call_FFI_rel s.ffi s'.ffi := by
  intro s env ds
  induction s, env, ds using evaluate_dec_list.induct
  all_goals
    intro t z h
    rw [evaluate_dec_list] at h 
  case case2 s env d e ds u A ha w r hb ia ib =>
    simp only [ha,hb] at h
    injection h with e1 e2
    subst t z
    have a1 := ia _ _ ha
    have b1 := ib _ _ hb
    exact rtcJoin a1 b1
  case case3 s env d e ds u err ha ia =>
    simp only [ha] at h
    injection h with e1 e2
    subst t z
    have a1 := ia _ _ ha
    exact a1
  case case4 s env a pat e hd u x ha =>
    simp only [ha,hd,if_true] at h
    injection h with e1 e2
    subst t z
    have a1 := (evaluate_call_FFI_rel_imp (β := φ) (γ := φ)).1 s env [e] _ _ ha
    exact a1
  case case5 s env a pat e hd u err ha =>
    simp only [ha,hd,if_true] at h
    injection h with e1 e2
    subst t z
    have a1 := (evaluate_call_FFI_rel_imp (β := φ) (γ := φ)).1 s env [e] _ _ ha
    exact a1
  case case16 s env m ds u r ha ia =>
    simp only [ha] at h
    injection h with e1 e2
    subst t z
    have a1 := ia _ _ ha
    exact a1
  case case17 s env l ds u A ha ia ib =>
    simp only [ha] at h
    have a1 := ia _ _ ha
    have b1 := ib _ _ h
    exact rtcJoin a1 b1
  case case18 s env l ds u err ha ia =>
    simp only [ha] at h
    injection h with e1 e2
    subst t z
    have a1 := ia _ _ ha
    exact a1
  all_goals
    try simp only [*] at h 
    repeat' (split at h <;> try contradiction)
    all_goals
      injection h with e1 e2
      subst t z
      
      exact RTC.refl _

end evaluate_dec
