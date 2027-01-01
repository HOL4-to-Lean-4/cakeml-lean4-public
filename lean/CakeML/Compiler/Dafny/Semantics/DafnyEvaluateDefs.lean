import CakeML.Prelude.M23Library
import CakeML.Compiler.Dafny.Semantics.DafnySemanticPrimitives
import CakeML.Compiler.Dafny.DafnyAst
import CakeML.Basis.Pure.Mlstring

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace dafny_evaluate
open HOL
open dafny_ast (bin_op exp lhs_exp member_decl member_name program rhs_exp statement type un_op)
open dafny_semanticPrimitives (all_values alloc_array declare_local do_bop do_cond do_sc do_uop error_result eval_forall exp_result get_array_len get_locs get_member heap_value index_array init_state lit_to_val mk_env pop_locals push_local push_locals read_local restore_caller sc_res sem_env set_prev set_up_call state stmt_result stop unset_prev unuse_old unuse_old_heap unuse_prev unuse_prev_heap update_array update_local use_old use_old_heap use_prev use_prev_heap valid_mod value value_has_type)
open mlstring (implode mlstring)

/- HOL4: ∀st₀ st₁ res. fix_clock st₀ (st₁,res) = (st₁ with clock := if st₁.clock ≤ st₀.clock then st₁.clock else st₀.clock,res) -/
def fix_clock {α : Type} : state → state × α → state × α
  | st₀, (st₁, res) =>
    ({ st₁ with clock := if state.clock st₁ ≤ state.clock st₀ then state.clock st₁ else state.clock st₀ }, res)

/- HOL4: ∀st. dec_clock st = st with clock := st.clock − 1 -/
def dec_clock (st : state) : state := { st with clock := state.clock st - 1 }

/- HOL4: (∀st l env. evaluate_exp st env (Lit l) = (st,Rval (lit_to_val l))) ∧
  (∀st name env.
     evaluate_exp st env (Var name) = case read_local st.locals name of NONE => (st,Rerr Rfail) | SOME v => (st,Rval v)) ∧
  (∀tst thn st₀ env els.
     evaluate_exp st₀ env (If tst thn els) =
     case evaluate_exp st₀ env tst of
       (st₁,Rval v) => (case do_cond v thn els of NONE => (st₁,Rerr Rfail) | SOME branch => evaluate_exp st₁ env branch)
     | (st₁,Rerr err) => (st₁,Rerr err)) ∧
  (∀uop st₀ env e.
     evaluate_exp st₀ env (UnOp uop e) =
     case evaluate_exp st₀ env e of
       (st₁,Rval v) => (case do_uop uop v of NONE => (st₁,Rerr Rfail) | SOME res => (st₁,Rval res))
     | (st₁,Rerr err) => (st₁,Rerr err)) ∧
  (∀st₀ e₁ e₀ env bop.
     evaluate_exp st₀ env (BinOp bop e₀ e₁) =
     case evaluate_exp st₀ env e₀ of
       (st₁,Rval v₀) =>
         (case do_sc bop v₀ of
            Done v => (st₁,Rval v)
          | Continue =>
            (case evaluate_exp st₁ env e₁ of
               (st₂,Rval v₁) => (case do_bop bop v₀ v₁ of NONE => (st₂,Rerr Rfail) | SOME res => (st₂,Rval res))
             | (st₂,Rerr err) => (st₂,Rerr err))
          | Abort => (st₁,Rerr Rfail))
     | (st₁,Rerr err) => (st₁,Rerr err)) ∧
  (∀st₀ env e.
     evaluate_exp st₀ env (ArrLen e) =
     case evaluate_exp st₀ env e of
       (st₁,Rval v) => (case get_array_len v of NONE => (st₁,Rerr Rfail) | SOME len => (st₁,Rval (IntV (&len))))
     | (st₁,Rerr err) => (st₁,Rerr err)) ∧
  (∀st₀ idx env arr.
     evaluate_exp st₀ env (ArrSel arr idx) =
     case evaluate_exp st₀ env arr of
       (st₁,Rval arr') =>
         (case evaluate_exp st₁ env idx of
            (st₂,Rval idx) => (case index_array st₂ arr' idx of NONE => (st₂,Rerr Rfail) | SOME v => (st₂,Rval v))
          | (st₂,Rerr err) => (st₂,Rerr err))
     | (st₁,Rerr err) => (st₁,Rerr err)) ∧
  (∀st₀ name env args.
     evaluate_exp st₀ env (FunCall name args) =
     case get_member name env.prog of
       NONE => (st₀,Rerr Rfail)
     | SOME (Method v1 v4 v5 v6 v7 v8 v9 v10 v11) => (st₀,Rerr Rfail)
     | SOME (Function v12 ins v14 v15 v16 v17 body) =>
       (let
          in_names = MAP FST ins
        in
          case evaluate_exps st₀ env args of
            (st₁,Rval in_vs) =>
              (case set_up_call st₁ in_names in_vs [] of
                 NONE => (st₁,Rerr Rfail)
               | SOME st₂ =>
                 if st₂.clock = 0 then (restore_caller st₂ st₁,Rerr Rtimeout)
                 else
                   case evaluate_exp (dec_clock st₂) env body of
                     (st₃,Rval v) => (restore_caller st₃ st₁,Rval v)
                   | (st₃,Rerr err) => (restore_caller st₃ st₁,Rerr err))
          | (st₁,Rerr err) => (st₁,Rerr err))) ∧
  (∀vt vn st env e.
     evaluate_exp st env (Forall (vn,vt) e) =
     (let eval v = evaluate_exp (push_local st vn v) env e in (st,eval_forall (all_values vt) eval))) ∧
  (∀st env e. evaluate_exp st env (Old e) = case evaluate_exp (use_old st) env e of (st₁,r) => (unuse_old st₁ st,r)) ∧
  (∀st env e.
     evaluate_exp st env (OldHeap e) = case evaluate_exp (use_old_heap st) env e of (st₁,r) => (unuse_old_heap st₁ st,r)) ∧
  (∀st env e. evaluate_exp st env (Prev e) = case evaluate_exp (use_prev st) env e of (st₁,r) => (unuse_prev st₁ st,r)) ∧
  (∀st env e.
     evaluate_exp st env (PrevHeap e) =
     case evaluate_exp (use_prev_heap st) env e of (st₁,r) => (unuse_prev_heap st₁ st,r)) ∧
  (∀st env e.
     evaluate_exp st env (SetPrev e) = case evaluate_exp (set_prev st) env e of (st₁,r) => (unset_prev st₁ st,r)) ∧
  (∀vars st env body.
     evaluate_exp st env (Let vars body) =
     (let
        (names,rhss) = UNZIP vars
      in
        if ¬ALL_DISTINCT names then (st,Rerr Rfail)
        else
          case evaluate_exps st env rhss of
            (st₁,Rval vs) =>
              (let
                 binds = ZIP (names,vs);
                 len_binds = LENGTH binds;
                 (st₂,res) = evaluate_exp (push_locals st₁ binds) env body
               in
                 case pop_locals len_binds st₂ of NONE => (st₂,Rerr Rfail) | SOME st₃ => (st₃,res))
          | (st₁,Rerr err) => (st₁,Rerr err))) ∧
  (∀st mods env body.
     evaluate_exp st env (ForallHeap mods body) =
     case evaluate_exps st env mods of
       (st₁,Rval vs) =>
         (case get_locs vs of
            NONE => (st₁,Rerr Rfail)
          | SOME locs =>
            (let
               eval hs = evaluate_exp (st₁ with heap := hs) env body
             in
               (st₁,eval_forall (valid_mod st.heap locs) eval)))
     | (st₁,Rerr err) => (st₁,Rerr err)) ∧ (∀st env. evaluate_exps st env [] = (st,Rval [])) ∧
  ∀st₀ es env e.
    evaluate_exps st₀ env (e::es) =
    case evaluate_exp st₀ env e of
      (st₁,Rval v) =>
        (case evaluate_exps st₁ env es of (st₂,Rval vs) => (st₂,Rval (v::vs)) | (st₂,Rerr err) => (st₂,Rerr err))
    | (st₁,Rerr err) => (st₁,Rerr err) -/
theorem Aux.fix_clock_le {α : Type} {s : state} {x : state × α} {s' : state} {r : α}
    (h : fix_clock s x = (s', r)) : state.clock s' ≤ state.clock s := by
  obtain ⟨s0, r0⟩ := x
  simp only [fix_clock, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  dsimp only
  split <;> omega

theorem Aux.fix_clock_id {α : Type} {s : state} {x : state × α} (h : state.clock x.1 ≤ state.clock s) : fix_clock s x = x := by
  obtain ⟨s0, r0⟩ := x
  have h : state.clock s0 ≤ state.clock s := h
  simp only [fix_clock, if_pos h]

theorem Aux.lex_le {a a' b b' : Nat} (h1 : a' ≤ a) (h2 : b' < b) :
    Prod.Lex (· < ·) (· < ·) (a', b') (a, b) := by
  rcases Nat.lt_or_eq_of_le h1 with h | h
  · exact Prod.Lex.left _ _ h
  · subst h; exact Prod.Lex.right _ h2

theorem Aux.do_cond_cases {α : Type} {v : value} {a b c : α} (h : do_cond v a b = some c) : c = a ∨ c = b := by
  unfold do_cond at h
  repeat' split at h
  all_goals simp_all

theorem Aux.do_cond_sizeOf {α : Type} [SizeOf α] {v : value} {a b c : α} (h : do_cond v a b = some c) : sizeOf c < 1 + sizeOf a + sizeOf b := by
  rcases Aux.do_cond_cases h with h | h <;> (rw [h]; omega)

theorem Aux.set_up_call_clock {st st' : state} {a : List mlstring} {b : List value} {c : List mlstring}
    (h : set_up_call st a b c = some st') : state.clock st' = state.clock st := by
  unfold set_up_call at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; rfl)

theorem Aux.sizeOf_unzip_snd {α β : Type} [SizeOf α] [SizeOf β] (l : List (α × β)) : sizeOf (UNZIP l).2 ≤ sizeOf l := by
  induction l with
  | nil => simp [UNZIP]
  | cons a l ih => obtain ⟨x, y⟩ := a; simp [UNZIP]; omega
mutual
def evaluate_exp : state → sem_env → exp → state × exp_result value
  | st, env, exp.Lit l => (st, exp_result.Rval (lit_to_val l))
  | st, env, exp.Var name =>
    match read_local (state.locals st) name with
    | none => (st, exp_result.Rerr error_result.Rfail)
    | some v => (st, exp_result.Rval v)
  | st₀, env, exp.Exp_If tst thn els =>
    match _h : fix_clock st₀ (evaluate_exp st₀ env tst) with
    | (st₁, .Rval v) =>
      (match _hc : do_cond v thn els with
      | none => (st₁, exp_result.Rerr error_result.Rfail)
      | some branch => evaluate_exp st₁ env branch)
    | (st₁, .Rerr err) => (st₁, exp_result.Rerr err)
  | st₀, env, exp.UnOp uop e =>
    match evaluate_exp st₀ env e with
    | (st₁, v2) =>
      match v2 with
      | .Rval v =>
        (match do_uop uop v with
        | none => (st₁, exp_result.Rerr error_result.Rfail)
        | some res => (st₁, exp_result.Rval res))
      | .Rerr err => (st₁, exp_result.Rerr err)
  | st₀, env, exp.BinOp bop e₀ e₁ =>
    match _h : fix_clock st₀ (evaluate_exp st₀ env e₀) with
    | (st₁, .Rval v₀) =>
      (match do_sc bop v₀ with
      | .Done v => (st₁, exp_result.Rval v)
      | .Continue =>
        (match evaluate_exp st₁ env e₁ with
        | (st₂, v1) =>
          match v1 with
          | .Rval v₁ =>
            (match do_bop bop v₀ v₁ with
            | none => (st₂, exp_result.Rerr error_result.Rfail)
            | some res => (st₂, exp_result.Rval res))
          | .Rerr err => (st₂, exp_result.Rerr err))
      | .Abort => (st₁, exp_result.Rerr error_result.Rfail))
    | (st₁, .Rerr err) => (st₁, exp_result.Rerr err)
  | st₀, env, exp.ArrLen e =>
    match evaluate_exp st₀ env e with
    | (st₁, v2) =>
      match v2 with
      | .Rval v =>
        (match get_array_len v with
        | none => (st₁, exp_result.Rerr error_result.Rfail)
        | some len => (st₁, exp_result.Rval (value.IntV (int_of_num len))))
      | .Rerr err => (st₁, exp_result.Rerr err)
  | st₀, env, exp.ArrSel arr idx =>
    match _h : fix_clock st₀ (evaluate_exp st₀ env arr) with
    | (st₁, .Rval arr') =>
      (match evaluate_exp st₁ env idx with
      | (st₂, v2) =>
        match v2 with
        | .Rval idx =>
          (match index_array st₂ arr' idx with
          | none => (st₂, exp_result.Rerr error_result.Rfail)
          | some v => (st₂, exp_result.Rval v))
        | .Rerr err => (st₂, exp_result.Rerr err))
    | (st₁, .Rerr err) => (st₁, exp_result.Rerr err)
  | st₀, env, exp.FunCall name args =>
    match get_member name (sem_env.prog env) with
    | none => (st₀, exp_result.Rerr error_result.Rfail)
    | some v13 =>
      match v13 with
      | .Method _ _ _ _ _ _ _ _ _ => (st₀, exp_result.Rerr error_result.Rfail)
      | .Function _ ins _ _ _ _ body =>
        let in_names := MAP Prod.fst ins;
        match _h : fix_clock st₀ (evaluate_exps st₀ env args) with
        | (st₁, .Rval in_vs) =>
          (match _hs : set_up_call st₁ in_names in_vs [] with
          | none => (st₁, exp_result.Rerr error_result.Rfail)
          | some st₂ =>
            if state.clock st₂ = 0 then (restore_caller st₂ st₁, exp_result.Rerr error_result.Rtimeout)
            else
              match evaluate_exp (dec_clock st₂) env body with
              | (st₃, v2) =>
                match v2 with
                | .Rval v => (restore_caller st₃ st₁, exp_result.Rval v)
                | .Rerr err => (restore_caller st₃ st₁, exp_result.Rerr err))
        | (st₁, .Rerr err) => (st₁, exp_result.Rerr err)
  | st, env, exp.Forall (vn, vt) e =>
    let eval := fun v => evaluate_exp (push_local st vn v) env e;
    (st, eval_forall (all_values vt) eval)
  | st, env, exp.Old e =>
    match evaluate_exp (use_old st) env e with
    | (st₁, r) => (unuse_old st₁ st, r)
  | st, env, exp.OldHeap e =>
    match evaluate_exp (use_old_heap st) env e with
    | (st₁, r) => (unuse_old_heap st₁ st, r)
  | st, env, exp.Prev e =>
    match evaluate_exp (use_prev st) env e with
    | (st₁, r) => (unuse_prev st₁ st, r)
  | st, env, exp.PrevHeap e =>
    match evaluate_exp (use_prev_heap st) env e with
    | (st₁, r) => (unuse_prev_heap st₁ st, r)
  | st, env, exp.SetPrev e =>
    match evaluate_exp (set_prev st) env e with
    | (st₁, r) => (unset_prev st₁ st, r)
  | st, env, exp.Let vars body =>
    let names := (UNZIP vars).1;
    let rhss := (UNZIP vars).2;
    if ¬ALL_DISTINCT names then (st, exp_result.Rerr error_result.Rfail)
    else
      match _h : fix_clock st (evaluate_exps st env rhss) with
      | (st₁, .Rval vs) =>
        (let binds := ZIP (names, vs);
        let len_binds := LENGTH binds;
        let (st₂, res) := evaluate_exp (push_locals st₁ binds) env body;
        match pop_locals len_binds st₂ with
        | none => (st₂, exp_result.Rerr error_result.Rfail)
        | some st₃ => (st₃, res))
      | (st₁, .Rerr err) => (st₁, exp_result.Rerr err)
  | st, env, exp.ForallHeap mods body =>
    match _h : fix_clock st (evaluate_exps st env mods) with
    | (st₁, .Rval vs) =>
      (match get_locs vs with
      | none => (st₁, exp_result.Rerr error_result.Rfail)
      | some locs =>
        let eval := fun hs => evaluate_exp { st₁ with heap := hs } env body;
        (st₁, eval_forall (valid_mod (state.heap st) locs) eval))
    | (st₁, .Rerr err) => (st₁, exp_result.Rerr err)
  termination_by st _ e => (state.clock st, sizeOf e)
  decreasing_by
    all_goals simp_wf
    all_goals (try have hle := Aux.fix_clock_le _h)
    all_goals (try have hb := Aux.do_cond_sizeOf _hc)
    all_goals first
      | exact Aux.lex_le (Nat.le_refl _) (by omega)
      | exact Aux.lex_le hle (by omega)
      | exact Aux.lex_le (Nat.le_refl _) (by have := Aux.sizeOf_unzip_snd vars; omega)
      | (apply Prod.Lex.left; have hs := Aux.set_up_call_clock _hs; simp only [dec_clock]; omega)
def evaluate_exps : state → sem_env → List exp → state × exp_result (List value)
  | st, env, [] => (st, exp_result.Rval [])
  | st₀, env, e :: es =>
    match _h : fix_clock st₀ (evaluate_exp st₀ env e) with
    | (st₁, .Rval v) =>
      (match evaluate_exps st₁ env es with
      | (st₂, v2) =>
        match v2 with
        | .Rval vs => (st₂, exp_result.Rval (v :: vs))
        | .Rerr err => (st₂, exp_result.Rerr err))
    | (st₁, .Rerr err) => (st₁, exp_result.Rerr err)
  termination_by st _ es => (state.clock st, sizeOf es)
  decreasing_by
    all_goals simp_wf
    all_goals (try have hle := Aux.fix_clock_le _h)
    all_goals (apply Aux.lex_le; (first | exact Nat.le_refl _ | exact hle); omega)
end

theorem Aux.pop_locals_clock {n : Nat} {st st' : state} (h : pop_locals n st = some st') : state.clock st' = state.clock st := by
  unfold pop_locals at h
  split at h
  all_goals first
    | (cases h; done)
    | (cases h; rfl)

set_option maxHeartbeats 2000000 in
theorem Aux.evaluate_clock : (∀ (st : state) (env : sem_env) (e : exp), state.clock (evaluate_exp st env e).1 ≤ state.clock st) ∧
    (∀ (st : state) (env : sem_env) (es : List exp), state.clock (evaluate_exps st env es).1 ≤ state.clock st) := by
  have key := evaluate_exp.mutual_induct
    (fun st env e => state.clock (evaluate_exp st env e).1 ≤ state.clock st)
    (fun st env es => state.clock (evaluate_exps st env es).1 ≤ state.clock st)
  apply key
  all_goals (clear key; intros)
  all_goals (try (rw [evaluate_exp]))
  all_goals (try (rw [evaluate_exps]))
  all_goals (repeat' split)
  all_goals grind [→ Aux.fix_clock_le, → Aux.set_up_call_clock, → Aux.pop_locals_clock, dec_clock, restore_caller,
    push_local, push_locals, use_old, use_old_heap, use_prev, use_prev_heap, set_prev, unuse_old, unuse_old_heap, unuse_prev, unuse_prev_heap, unset_prev]

theorem Aux.fix_exp (st : state) (env : sem_env) (e : exp) : fix_clock st (evaluate_exp st env e) = evaluate_exp st env e :=
  Aux.fix_clock_id (Aux.evaluate_clock.1 st env e)

theorem Aux.fix_exps (st : state) (env : sem_env) (es : List exp) : fix_clock st (evaluate_exps st env es) = evaluate_exps st env es :=
  Aux.fix_clock_id (Aux.evaluate_clock.2 st env es)

theorem Aux.exp_eqs : (∀ (st : state) (l : dafny_ast.lit) (env : sem_env),
    evaluate_exp st env (exp.Lit l) = (st, exp_result.Rval (lit_to_val l))) ∧
  (∀ (st : state) (name : mlstring) (env : sem_env),
      evaluate_exp st env (exp.Var name) =
        match read_local st.locals name with
        | none => (st, exp_result.Rerr error_result.Rfail)
        | some v => (st, exp_result.Rval v)) ∧
    (∀ (tst thn : exp) (st₀ : state) (env : sem_env) (els : exp),
        evaluate_exp st₀ env (tst.Exp_If thn els) =
          match evaluate_exp st₀ env tst with
          | (st₁, v2) =>
            match v2 with
            | .Rval v =>
              (match do_cond v thn els with
              | none => (st₁, exp_result.Rerr error_result.Rfail)
              | some branch => evaluate_exp st₁ env branch)
            | .Rerr err => (st₁, exp_result.Rerr err)) ∧
      (∀ (uop : un_op) (st₀ : state) (env : sem_env) (e : exp),
          evaluate_exp st₀ env (exp.UnOp uop e) =
            match evaluate_exp st₀ env e with
            | (st₁, v2) =>
              match v2 with
              | .Rval v =>
                (match do_uop uop v with
                | none => (st₁, exp_result.Rerr error_result.Rfail)
                | some res => (st₁, exp_result.Rval res))
              | .Rerr err => (st₁, exp_result.Rerr err)) ∧
        (∀ (st₀ : state) (e₁ e₀ : exp) (env : sem_env) (bop : bin_op),
            evaluate_exp st₀ env (exp.BinOp bop e₀ e₁) =
              match evaluate_exp st₀ env e₀ with
              | (st₁, v3) =>
                match v3 with
                | .Rval v₀ =>
                  (match do_sc bop v₀ with
                  | .Done v => (st₁, exp_result.Rval v)
                  | .Continue =>
                    (match evaluate_exp st₁ env e₁ with
                    | (st₂, v1) =>
                      match v1 with
                      | .Rval v₁ =>
                        (match do_bop bop v₀ v₁ with
                        | none => (st₂, exp_result.Rerr error_result.Rfail)
                        | some res => (st₂, exp_result.Rval res))
                      | .Rerr err => (st₂, exp_result.Rerr err))
                  | .Abort => (st₁, exp_result.Rerr error_result.Rfail))
                | .Rerr err => (st₁, exp_result.Rerr err)) ∧
          (∀ (st₀ : state) (env : sem_env) (e : exp),
              evaluate_exp st₀ env e.ArrLen =
                match evaluate_exp st₀ env e with
                | (st₁, v2) =>
                  match v2 with
                  | .Rval v =>
                    (match get_array_len v with
                    | none => (st₁, exp_result.Rerr error_result.Rfail)
                    | some len => (st₁, exp_result.Rval (value.IntV (int_of_num len))))
                  | .Rerr err => (st₁, exp_result.Rerr err)) ∧
            (∀ (st₀ : state) (idx : exp) (env : sem_env) (arr : exp),
                evaluate_exp st₀ env (arr.ArrSel idx) =
                  match evaluate_exp st₀ env arr with
                  | (st₁, v3) =>
                    match v3 with
                    | .Rval arr' =>
                      (match evaluate_exp st₁ env idx with
                      | (st₂, v2) =>
                        match v2 with
                        | .Rval idx =>
                          (match index_array st₂ arr' idx with
                          | none => (st₂, exp_result.Rerr error_result.Rfail)
                          | some v => (st₂, exp_result.Rval v))
                        | .Rerr err => (st₂, exp_result.Rerr err))
                    | .Rerr err => (st₁, exp_result.Rerr err)) ∧
              (∀ (st₀ : state) (name : mlstring) (env : sem_env) (args : List exp),
                  evaluate_exp st₀ env (exp.FunCall name args) =
                    match get_member name env.prog with
                    | none => (st₀, exp_result.Rerr error_result.Rfail)
                    | some v13 =>
                      match v13 with
                      | .Method _ _ _ _ _ _ _ _ _ => (st₀, exp_result.Rerr error_result.Rfail)
                      | .Function _ ins _ _ _ _ body =>
                        let in_names := MAP Prod.fst ins;
                        match evaluate_exps st₀ env args with
                        | (st₁, v3) =>
                          match v3 with
                          | .Rval in_vs =>
                            (match set_up_call st₁ in_names in_vs [] with
                            | none => (st₁, exp_result.Rerr error_result.Rfail)
                            | some st₂ =>
                              if st₂.clock = 0 then (restore_caller st₂ st₁, exp_result.Rerr error_result.Rtimeout)
                              else
                                match evaluate_exp (dec_clock st₂) env body with
                                | (st₃, v2) =>
                                  match v2 with
                                  | .Rval v => (restore_caller st₃ st₁, exp_result.Rval v)
                                  | .Rerr err => (restore_caller st₃ st₁, exp_result.Rerr err))
                          | .Rerr err => (st₁, exp_result.Rerr err)) ∧
                (∀ (vt : type) (vn : mlstring) (st : state) (env : sem_env) (e : exp),
                    evaluate_exp st env (exp.Forall (vn, vt) e) =
                      let eval := fun v => evaluate_exp (push_local st vn v) env e;
                      (st, eval_forall (all_values vt) eval)) ∧
                  (∀ (st : state) (env : sem_env) (e : exp),
                      evaluate_exp st env e.Old =
                        match evaluate_exp (use_old st) env e with
                        | (st₁, r) => (unuse_old st₁ st, r)) ∧
                    (∀ (st : state) (env : sem_env) (e : exp),
                        evaluate_exp st env e.OldHeap =
                          match evaluate_exp (use_old_heap st) env e with
                          | (st₁, r) => (unuse_old_heap st₁ st, r)) ∧
                      (∀ (st : state) (env : sem_env) (e : exp),
                          evaluate_exp st env e.Prev =
                            match evaluate_exp (use_prev st) env e with
                            | (st₁, r) => (unuse_prev st₁ st, r)) ∧
                        (∀ (st : state) (env : sem_env) (e : exp),
                            evaluate_exp st env e.PrevHeap =
                              match evaluate_exp (use_prev_heap st) env e with
                              | (st₁, r) => (unuse_prev_heap st₁ st, r)) ∧
                          (∀ (st : state) (env : sem_env) (e : exp),
                              evaluate_exp st env e.SetPrev =
                                match evaluate_exp (set_prev st) env e with
                                | (st₁, r) => (unset_prev st₁ st, r)) ∧
                            (∀ (vars : List (mlstring × exp)) (st : state) (env : sem_env) (body : exp),
                                evaluate_exp st env (exp.Let vars body) =
                                  let (names, rhss) := UNZIP vars;
                                  if ¬ALL_DISTINCT names then (st, exp_result.Rerr error_result.Rfail)
                                  else
                                    match evaluate_exps st env rhss with
                                    | (st₁, v1) =>
                                      match v1 with
                                      | .Rval vs =>
                                        (let binds := ZIP (names, vs);
                                        let len_binds := LENGTH binds;
                                        let (st₂, res) := evaluate_exp (push_locals st₁ binds) env body;
                                        match pop_locals len_binds st₂ with
                                        | none => (st₂, exp_result.Rerr error_result.Rfail)
                                        | some st₃ => (st₃, res))
                                      | .Rerr err => (st₁, exp_result.Rerr err)) ∧
                              (∀ (st : state) (mods : List exp) (env : sem_env) (body : exp),
                                  evaluate_exp st env (exp.ForallHeap mods body) =
                                    match evaluate_exps st env mods with
                                    | (st₁, v1) =>
                                      match v1 with
                                      | .Rval vs =>
                                        (match get_locs vs with
                                        | none => (st₁, exp_result.Rerr error_result.Rfail)
                                        | some locs =>
                                          let eval := fun hs => evaluate_exp { st₁ with heap := hs } env body;
                                          (st₁, eval_forall (valid_mod st.heap locs) eval))
                                      | .Rerr err => (st₁, exp_result.Rerr err)) ∧
                                (∀ (st : state) (env : sem_env), evaluate_exps st env [] = (st, exp_result.Rval [])) ∧
                                  ∀ (st₀ : state) (es : List exp) (env : sem_env) (e : exp),
                                    evaluate_exps st₀ env (e :: es) =
                                      match evaluate_exp st₀ env e with
                                      | (st₁, v3) =>
                                        match v3 with
                                        | .Rval v =>
                                          (match evaluate_exps st₁ env es with
                                          | (st₂, v2) =>
                                            match v2 with
                                            | .Rval vs => (st₂, exp_result.Rval (v :: vs))
                                            | .Rerr err => (st₂, exp_result.Rerr err))
                                        | .Rerr err => (st₁, exp_result.Rerr err) := by
  (repeat' apply And.intro) <;> intros
  all_goals (first | rw [dafny_evaluate.evaluate_exps] | rw [dafny_evaluate.evaluate_exp])
  all_goals (repeat' (split <;> (try simp only [dafny_evaluate.Aux.fix_exp, dafny_evaluate.Aux.fix_exps] at *) <;> (try simp only [*])))
  all_goals (try (simp_all [dafny_evaluate.Aux.fix_exp, dafny_evaluate.Aux.fix_exps]; done))

/- HOL4: (∀st env e. evaluate_rhs_exp st env (ExpRhs e) = evaluate_exp st env e) ∧
  ∀st₀ env len init ty.
    evaluate_rhs_exp st₀ env (ArrAlloc len init ty) =
    case evaluate_exp st₀ env len of
      (st₁,Rval len) =>
        (case evaluate_exp st₁ env init of
           (st₂,Rval init) =>
             (case alloc_array st₂ len init ty of NONE => (st₂,Rerr Rfail) | SOME (st₃,arr) => (st₃,Rval arr))
         | (st₂,Rerr err) => (st₂,Rerr err))
    | (st₁,Rerr err) => (st₁,Rerr err) -/
def evaluate_rhs_exp : state → sem_env → rhs_exp → state × exp_result value
  | st, env, rhs_exp.ExpRhs e => evaluate_exp st env e
  | st₀, env, rhs_exp.ArrAlloc len init ty =>
    match evaluate_exp st₀ env len with
    | (st₁, v3) =>
      match v3 with
      | .Rval len =>
        (match evaluate_exp st₁ env init with
        | (st₂, v2) =>
          match v2 with
          | .Rval init =>
            (match alloc_array st₂ len init ty with
            | none => (st₂, exp_result.Rerr error_result.Rfail)
            | some v =>
              match v with
              | (st₃, arr) => (st₃, exp_result.Rval arr))
          | .Rerr err => (st₂, exp_result.Rerr err))
      | .Rerr err => (st₁, exp_result.Rerr err)

/- HOL4: (∀st env. evaluate_rhs_exps st env [] = (st,Rval [])) ∧
  ∀st₀ env e es.
    evaluate_rhs_exps st₀ env (e::es) =
    case evaluate_rhs_exp st₀ env e of
      (st₁,Rval v) =>
        (case evaluate_rhs_exps st₁ env es of (st₂,Rval vs) => (st₂,Rval (v::vs)) | (st₂,Rerr err) => (st₂,Rerr err))
    | (st₁,Rerr err) => (st₁,Rerr err) -/
def evaluate_rhs_exps : state → sem_env → List rhs_exp → state × exp_result (List value)
  | st, env, [] => (st, exp_result.Rval [])
  | st₀, env, e :: es =>
    match evaluate_rhs_exp st₀ env e with
    | (st₁, v3) =>
      match v3 with
      | .Rval v =>
        (match evaluate_rhs_exps st₁ env es with
        | (st₂, v2) =>
          match v2 with
          | .Rval vs => (st₂, exp_result.Rval (v :: vs))
          | .Rerr err => (st₂, exp_result.Rerr err))
      | .Rerr err => (st₁, exp_result.Rerr err)

/- HOL4: assign_value st₀ env (VarLhs var) val =
  (case update_local st₀ var val of NONE => (st₀,Rstop (Serr Rfail)) | SOME st₁ => (st₁,Rcont)) ∧
  assign_value st₀ env (ArrSelLhs arr idx) val =
  case evaluate_exp st₀ env arr of
    (st₁,Rval arr) =>
      (case evaluate_exp st₁ env idx of
         (st₂,Rval idx) =>
           (case update_array st₂ arr idx val of NONE => (st₂,Rstop (Serr Rfail)) | SOME st₃ => (st₃,Rcont))
       | (st₂,Rerr err) => (st₂,Rstop (Serr err)))
  | (st₁,Rerr err) => (st₁,Rstop (Serr err)) -/
def assign_value : state → sem_env → lhs_exp → value → state × stmt_result
  | st₀, env, lhs_exp.VarLhs var, val =>
    match update_local st₀ var val with
    | none => (st₀, stmt_result.Rstop (stop.Serr error_result.Rfail))
    | some st₁ => (st₁, stmt_result.Rcont)
  | st₀, env, lhs_exp.ArrSelLhs arr idx, val =>
    match evaluate_exp st₀ env arr with
    | (st₁, v2) =>
      match v2 with
      | .Rval arr =>
        (match evaluate_exp st₁ env idx with
        | (st₂, v1) =>
          match v1 with
          | .Rval idx =>
            (match update_array st₂ arr idx val with
            | none => (st₂, stmt_result.Rstop (stop.Serr error_result.Rfail))
            | some st₃ => (st₃, stmt_result.Rcont))
          | .Rerr err => (st₂, stmt_result.Rstop (stop.Serr err)))
      | .Rerr err => (st₁, stmt_result.Rstop (stop.Serr err))

/- HOL4: (∀st env. assign_values st env [] [] = (st,Rcont)) ∧
  (∀vs v st₀ lhss lhs env.
     assign_values st₀ env (lhs::lhss) (v::vs) =
     case assign_value st₀ env lhs v of
       (st₁,Rcont) => assign_values st₁ env lhss vs
     | (st₁,Rstop stp) => (st₁,Rstop stp)) ∧
  (∀v13 v12 st env. assign_values st env [] (v12::v13) = (st,Rstop (Serr Rfail))) ∧
  ∀v9 v8 st env. assign_values st env (v8::v9) [] = (st,Rstop (Serr Rfail)) -/
def assign_values : state → sem_env → List lhs_exp → List value → state × stmt_result
  | st, env, [], [] => (st, stmt_result.Rcont)
  | st₀, env, lhs :: lhss, v :: vs =>
    match assign_value st₀ env lhs v with
    | (st₁, v1) =>
      match v1 with
      | .Rcont => assign_values st₁ env lhss vs
      | .Rstop stp => (st₁, stmt_result.Rstop stp)
  | st, env, [], v12 :: v13 => (st, stmt_result.Rstop (stop.Serr error_result.Rfail))
  | st, env, v8 :: v9, [] => (st, stmt_result.Rstop (stop.Serr error_result.Rfail))

/- HOL4: STOP = I -/
def STOP {α : Type} : α → α := I

/- HOL4: (∀st env. evaluate_stmt st env Skip = (st,Rcont)) ∧
  (∀st₀ env e.
     evaluate_stmt st₀ env (Assert e) =
     case evaluate_exp st₀ env e of
       (st₁,Rval (BoolV T)) => (st₀,Rcont)
     | (st₁,Rval vs) => (st₀,Rstop (Serr Rfail))
     | (st₁,Rerr err) => (st₀,Rstop (Serr err))) ∧
  (∀st₀ stmt₂ stmt₁ env.
     evaluate_stmt st₀ env (Then stmt₁ stmt₂) =
     case evaluate_stmt st₀ env stmt₁ of (st₁,Rcont) => evaluate_stmt st₁ env stmt₂ | (st₁,Rstop stp) => (st₁,Rstop stp)) ∧
  (∀tst thn st₀ env els.
     evaluate_stmt st₀ env (If tst thn els) =
     case evaluate_exp st₀ env tst of
       (st₁,Rval tst') =>
         (case do_cond tst' thn els of NONE => (st₁,Rstop (Serr Rfail)) | SOME branch => evaluate_stmt st₁ env branch)
     | (st₁,Rerr err) => (st₁,Rstop (Serr err))) ∧
  (∀st₀ scope local env.
     evaluate_stmt st₀ env (Dec local scope) =
     (let
        (st₁,res) = evaluate_stmt (declare_local st₀ (FST local)) env scope
      in
        case pop_locals 1 st₁ of NONE => (st₁,Rstop (Serr Rfail)) | SOME st₂ => (st₂,res))) ∧
  (∀st₀ env ass.
     evaluate_stmt st₀ env (Assign ass) =
     case evaluate_rhs_exps st₀ env (MAP SND ass) of
       (st₁,Rval vals) => assign_values st₁ env (MAP FST ass) vals
     | (st₁,Rerr err) => (st₁,Rstop (Serr err))) ∧
  (∀st₀ mods invs guard env decrs body.
     evaluate_stmt st₀ env (While guard invs decrs mods body) =
     if st₀.clock = 0 then (st₀,Rstop (Serr Rtimeout))
     else
       case evaluate_exp (dec_clock st₀) env guard of
         (st₁,Rval (BoolV F)) => (st₁,Rcont)
       | (st₁,Rval (BoolV T)) =>
         (case evaluate_stmt st₁ env body of
            (st₂,Rcont) => evaluate_stmt st₂ env (STOP (While guard invs decrs mods body))
          | (st₂,Rstop stp) => (st₂,Rstop stp))
       | (st₁,Rval guard_v) => (st₁,Rstop (Serr Rfail))
       | (st₁,Rerr err) => (st₁,Rstop (Serr err))) ∧
  (∀t st₀ env e.
     evaluate_stmt st₀ env (Print e t) =
     case evaluate_exp st₀ env e of
       (st₁,Rval v) => if ¬value_has_type t v then (st₁,Rstop (Serr Rfail)) else (st₁,Rcont)
     | (st₁,Rerr err) => (st₁,Rstop (Serr err))) ∧
  (∀st₀ name lhss env args.
     evaluate_stmt st₀ env (MetCall lhss name args) =
     case get_member name env.prog of
       NONE => (st₀,Rstop (Serr Rfail))
     | SOME (Method v ins v5 v6 v7 v8 outs v10 body) =>
       (let
          in_ns = MAP FST ins;
          out_ns = MAP FST outs
        in
          case evaluate_exps st₀ env args of
            (st₁,Rval in_vs) =>
              (case set_up_call st₁ in_ns in_vs out_ns of
                 NONE => (st₁,Rstop (Serr Rfail))
               | SOME st₂ =>
                 if st₂.clock = 0 then (restore_caller st₂ st₁,Rstop (Serr Rtimeout))
                 else
                   case evaluate_stmt (dec_clock st₂) env body of
                     (st₃,Rcont) => (restore_caller st₃ st₁,Rstop (Serr Rfail))
                   | (st₃,Rstop Sret) =>
                     (let
                        st₄ = restore_caller st₃ st₁
                      in
                        case OPT_MMAP (read_local st₃.locals) out_ns of
                          NONE => (st₄,Rstop (Serr Rfail))
                        | SOME out_vs =>
                          if LENGTH lhss ≠ LENGTH out_vs then (st₄,Rstop (Serr Rfail))
                          else assign_values st₄ env lhss out_vs)
                   | (st₃,Rstop (Serr err)) => (restore_caller st₃ st₁,Rstop (Serr err)))
          | (st₁,Rerr err) => (st₁,Rstop (Serr err)))
     | SOME (Function v12 v13 v14 v15 v16 v17 v18) => (st₀,Rstop (Serr Rfail))) ∧
  ∀st env. evaluate_stmt st env Return = (st,Rstop Sret) -/
theorem Aux.exp_clock {st st' : state} {env : sem_env} {e : exp} {r : exp_result value}
    (h : evaluate_exp st env e = (st', r)) : state.clock st' ≤ state.clock st := by
  have := Aux.evaluate_clock.1 st env e
  rwa [h] at this

theorem Aux.exps_clock {st st' : state} {env : sem_env} {es : List exp} {r : exp_result (List value)}
    (h : evaluate_exps st env es = (st', r)) : state.clock st' ≤ state.clock st := by
  have := Aux.evaluate_clock.2 st env es
  rwa [h] at this

theorem Aux.rhs_exp_clock (st : state) (env : sem_env) (e : rhs_exp) : state.clock (evaluate_rhs_exp st env e).1 ≤ state.clock st := by
  cases e with
  | ExpRhs e => simp only [evaluate_rhs_exp]; exact Aux.evaluate_clock.1 _ _ _
  | ArrAlloc len init ty =>
    simp only [evaluate_rhs_exp]
    have h1 := Aux.evaluate_clock.1 st env len
    rcases e1 : evaluate_exp st env len with ⟨st₁, r1⟩
    rw [e1] at h1
    cases r1 with
    | Rerr err => exact h1
    | Rval v1 =>
      have h2 := Aux.evaluate_clock.1 st₁ env init
      rcases e2 : evaluate_exp st₁ env init with ⟨st₂, r2⟩
      rw [e2] at h2
      cases r2 with
      | Rerr err => simp only [e2]; exact Nat.le_trans h2 h1
      | Rval v2 =>
        simp only [e2]
        cases e3 : alloc_array st₂ v1 v2 ty with
        | none => exact Nat.le_trans h2 h1
        | some p =>
          obtain ⟨st₃, arr⟩ := p
          have h3 : state.clock st₃ = state.clock st₂ := by
            unfold alloc_array at e3
            split at e3
            · cases e3
            · cases e3; rfl
          exact h3 ▸ Nat.le_trans h2 h1

theorem Aux.rhs_exps_clock (env : sem_env) (es : List rhs_exp) : ∀ (st : state), state.clock (evaluate_rhs_exps st env es).1 ≤ state.clock st := by
  induction es with
  | nil => intro st; simp only [evaluate_rhs_exps]; exact Nat.le_refl _
  | cons e es ih =>
    intro st
    simp only [evaluate_rhs_exps]
    have h1 := Aux.rhs_exp_clock st env e
    rcases e1 : evaluate_rhs_exp st env e with ⟨st₁, r1⟩
    rw [e1] at h1
    cases r1 with
    | Rerr err => exact h1
    | Rval v1 =>
      have h2 := ih st₁
      rcases e2 : evaluate_rhs_exps st₁ env es with ⟨st₂, r2⟩
      rw [e2] at h2
      cases r2 <;> simp only [e2] <;> exact Nat.le_trans h2 h1

theorem Aux.assign_value_clock (st : state) (env : sem_env) (l : lhs_exp) (v : value) :
    state.clock (assign_value st env l v).1 ≤ state.clock st := by
  cases l with
  | VarLhs x =>
    simp only [assign_value]
    cases e1 : update_local st x v with
    | none => exact Nat.le_refl _
    | some st₁ =>
      have : state.clock st₁ = state.clock st := by
        unfold update_local at e1
        split at e1
        · cases e1
        · cases e1; rfl
      exact Nat.le_of_eq this
  | ArrSelLhs arr idx =>
    simp only [assign_value]
    have h1 := Aux.evaluate_clock.1 st env arr
    rcases e1 : evaluate_exp st env arr with ⟨st₁, r1⟩
    rw [e1] at h1
    cases r1 with
    | Rerr err => exact h1
    | Rval v1 =>
      have h2 := Aux.evaluate_clock.1 st₁ env idx
      rcases e2 : evaluate_exp st₁ env idx with ⟨st₂, r2⟩
      rw [e2] at h2
      cases r2 with
      | Rerr err => simp only [e2]; exact Nat.le_trans h2 h1
      | Rval v2 =>
        simp only [e2]
        cases e3 : update_array st₂ v1 v2 v with
        | none => exact Nat.le_trans h2 h1
        | some st₃ =>
          have h3 : state.clock st₃ = state.clock st₂ := by
            unfold update_array at e3
            repeat' split at e3
            all_goals first
              | (cases e3; done)
              | (cases e3; rfl)
          exact h3 ▸ Nat.le_trans h2 h1

theorem Aux.assign_values_clock (env : sem_env) (ls : List lhs_exp) : ∀ (st : state) (vs : List value),
    state.clock (assign_values st env ls vs).1 ≤ state.clock st := by
  induction ls with
  | nil => intro st vs; cases vs <;> simp only [assign_values] <;> exact Nat.le_refl _
  | cons l ls ih =>
    intro st vs
    cases vs with
    | nil => simp only [assign_values]; exact Nat.le_refl _
    | cons v vs =>
      simp only [assign_values]
      have h1 := Aux.assign_value_clock st env l v
      rcases e1 : assign_value st env l v with ⟨st₁, r1⟩
      rw [e1] at h1
      cases r1 with
      | Rcont => exact Nat.le_trans (ih _ _) h1
      | Rstop s => exact h1
def evaluate_stmt : state → sem_env → statement → state × stmt_result
  | st, env, statement.Skip => (st, stmt_result.Rcont)
  | st₀, env, statement.Assert e =>
    match evaluate_exp st₀ env e with
    | (_, v1) =>
      match v1 with
      | .Rval vs =>
        if vs = value.BoolV True then (st₀, stmt_result.Rcont)
        else (st₀, stmt_result.Rstop (stop.Serr error_result.Rfail))
      | .Rerr err => (st₀, stmt_result.Rstop (stop.Serr err))
  | st₀, env, statement.Then stmt₁ stmt₂ =>
    match _h : fix_clock st₀ (evaluate_stmt st₀ env stmt₁) with
    | (st₁, .Rcont) => evaluate_stmt st₁ env stmt₂
    | (st₁, .Rstop stp) => (st₁, stmt_result.Rstop stp)
  | st₀, env, statement.If tst thn els =>
    match _he : evaluate_exp st₀ env tst with
    | (st₁, v1) =>
      match v1 with
      | .Rval tst' =>
        (match _hc : do_cond tst' thn els with
        | none => (st₁, stmt_result.Rstop (stop.Serr error_result.Rfail))
        | some branch => evaluate_stmt st₁ env branch)
      | .Rerr err => (st₁, stmt_result.Rstop (stop.Serr err))
  | st₀, env, statement.Dec «local» scope =>
    let (st₁, res) := evaluate_stmt (declare_local st₀ (Prod.fst «local»)) env scope;
    match pop_locals 1 st₁ with
    | none => (st₁, stmt_result.Rstop (stop.Serr error_result.Rfail))
    | some st₂ => (st₂, res)
  | st₀, env, statement.Assign ass =>
    match evaluate_rhs_exps st₀ env (MAP Prod.snd ass) with
    | (st₁, v1) =>
      match v1 with
      | .Rval vals => assign_values st₁ env (MAP Prod.fst ass) vals
      | .Rerr err => (st₁, stmt_result.Rstop (stop.Serr err))
  | st₀, env, statement.While guard invs decrs mods body =>
    if state.clock st₀ = 0 then (st₀, stmt_result.Rstop (stop.Serr error_result.Rtimeout))
    else
      match _he : evaluate_exp (dec_clock st₀) env guard with
      | (st₁, v2) =>
        match v2 with
        | .Rval guard_v =>
          (if guard_v = value.BoolV False then (st₁, stmt_result.Rcont)
          else
            if guard_v = value.BoolV True then
              match _h : fix_clock st₁ (evaluate_stmt st₁ env body) with
              | (st₂, .Rcont) => evaluate_stmt st₂ env (STOP (statement.While guard invs decrs mods body))
              | (st₂, .Rstop stp) => (st₂, stmt_result.Rstop stp)
            else (st₁, stmt_result.Rstop (stop.Serr error_result.Rfail)))
        | .Rerr err => (st₁, stmt_result.Rstop (stop.Serr err))
  | st₀, env, statement.Print e t =>
    match evaluate_exp st₀ env e with
    | (st₁, v2) =>
      match v2 with
      | .Rval v =>
        if ¬value_has_type t v then (st₁, stmt_result.Rstop (stop.Serr error_result.Rfail)) else (st₁, stmt_result.Rcont)
      | .Rerr err => (st₁, stmt_result.Rstop (stop.Serr err))
  | st₀, env, statement.MetCall lhss name args =>
    match get_member name (sem_env.prog env) with
    | none => (st₀, stmt_result.Rstop (stop.Serr error_result.Rfail))
    | some v4 =>
      match v4 with
      | .Method _ ins _ _ _ _ outs _ body =>
        (let in_ns := MAP Prod.fst ins;
        let out_ns := MAP Prod.fst outs;
        match _he : evaluate_exps st₀ env args with
        | (st₁, v3) =>
          match v3 with
          | .Rval in_vs =>
            (match _hs : set_up_call st₁ in_ns in_vs out_ns with
            | none => (st₁, stmt_result.Rstop (stop.Serr error_result.Rfail))
            | some st₂ =>
              if state.clock st₂ = 0 then (restore_caller st₂ st₁, stmt_result.Rstop (stop.Serr error_result.Rtimeout))
              else
                match evaluate_stmt (dec_clock st₂) env body with
                | (st₃, v1) =>
                  match v1 with
                  | .Rcont => (restore_caller st₃ st₁, stmt_result.Rstop (stop.Serr error_result.Rfail))
                  | .Rstop v2 =>
                    match v2 with
                    | .Sret =>
                      (let st₄ := restore_caller st₃ st₁;
                      match OPT_MMAP (read_local (state.locals st₃)) out_ns with
                      | none => (st₄, stmt_result.Rstop (stop.Serr error_result.Rfail))
                      | some out_vs =>
                        if ¬LENGTH lhss = LENGTH out_vs then (st₄, stmt_result.Rstop (stop.Serr error_result.Rfail))
                        else assign_values st₄ env lhss out_vs)
                    | .Serr err => (restore_caller st₃ st₁, stmt_result.Rstop (stop.Serr err)))
          | .Rerr err => (st₁, stmt_result.Rstop (stop.Serr err)))
      | .Function _ _ _ _ _ _ _ => (st₀, stmt_result.Rstop (stop.Serr error_result.Rfail))
  | st, env, statement.Return => (st, stmt_result.Rstop stop.Sret)
  termination_by st _ s => (state.clock st, sizeOf s)
  decreasing_by
    all_goals simp_wf
    all_goals (try simp only [STOP, I])
    all_goals (try have hle := Aux.fix_clock_le _h)
    all_goals (try have hx := Aux.exp_clock _he)
    all_goals (try have hxs := Aux.exps_clock _he)
    all_goals (try have hc := Aux.do_cond_sizeOf _hc)
    all_goals (try have hs := Aux.set_up_call_clock _hs)
    all_goals first
      | exact Aux.lex_le (Nat.le_refl _) (by omega)
      | exact Aux.lex_le hle (by omega)
      | exact Aux.lex_le hx (by omega)
      | (apply Prod.Lex.left; simp only [dec_clock] at *; omega)

set_option maxHeartbeats 2000000 in
theorem Aux.stmt_clock (st : state) (env : sem_env) (s : statement) : state.clock (evaluate_stmt st env s).1 ≤ state.clock st := by
  have key := evaluate_stmt.induct (fun st env s => state.clock (evaluate_stmt st env s).1 ≤ state.clock st)
  refine (?_ : ∀ st env s, state.clock (evaluate_stmt st env s).1 ≤ state.clock st) st env s
  apply key
  all_goals (clear key; intros)
  all_goals (rw [evaluate_stmt])
  all_goals (try (simp only [STOP, I] at *))
  all_goals (repeat' split)
  all_goals grind [→ Aux.fix_clock_le, → Aux.exp_clock, → Aux.exps_clock, → Aux.set_up_call_clock, → Aux.pop_locals_clock, Aux.rhs_exps_clock, Aux.assign_values_clock, dec_clock, restore_caller, declare_local]

theorem Aux.fix_stmt (st : state) (env : sem_env) (s : statement) : fix_clock st (evaluate_stmt st env s) = evaluate_stmt st env s :=
  Aux.fix_clock_id (Aux.stmt_clock st env s)

theorem Aux.stmt_eqs : (∀ (st : state) (env : sem_env), evaluate_stmt st env statement.Skip = (st, stmt_result.Rcont)) ∧
  (∀ (st₀ : state) (env : sem_env) (e : exp),
      evaluate_stmt st₀ env (statement.Assert e) =
        match evaluate_exp st₀ env e with
        | (_, v1) =>
          match v1 with
          | .Rval vs =>
            if vs = value.BoolV True then (st₀, stmt_result.Rcont)
            else (st₀, stmt_result.Rstop (stop.Serr error_result.Rfail))
          | .Rerr err => (st₀, stmt_result.Rstop (stop.Serr err))) ∧
    (∀ (st₀ : state) (stmt₂ stmt₁ : statement) (env : sem_env),
        evaluate_stmt st₀ env (stmt₁.Then stmt₂) =
          match evaluate_stmt st₀ env stmt₁ with
          | (st₁, v1) =>
            match v1 with
            | .Rcont => evaluate_stmt st₁ env stmt₂
            | .Rstop stp => (st₁, stmt_result.Rstop stp)) ∧
      (∀ (tst : exp) (thn : statement) (st₀ : state) (env : sem_env) (els : statement),
          evaluate_stmt st₀ env (statement.If tst thn els) =
            match evaluate_exp st₀ env tst with
            | (st₁, v1) =>
              match v1 with
              | .Rval tst' =>
                (match do_cond tst' thn els with
                | none => (st₁, stmt_result.Rstop (stop.Serr error_result.Rfail))
                | some branch => evaluate_stmt st₁ env branch)
              | .Rerr err => (st₁, stmt_result.Rstop (stop.Serr err))) ∧
        (∀ (st₀ : state) (scope : statement) («local» : mlstring × type) (env : sem_env),
            evaluate_stmt st₀ env (statement.Dec «local» scope) =
              let (st₁, res) := evaluate_stmt (declare_local st₀ «local».fst) env scope;
              match pop_locals 1 st₁ with
              | none => (st₁, stmt_result.Rstop (stop.Serr error_result.Rfail))
              | some st₂ => (st₂, res)) ∧
          (∀ (st₀ : state) (env : sem_env) (ass : List (lhs_exp × rhs_exp)),
              evaluate_stmt st₀ env (statement.Assign ass) =
                match evaluate_rhs_exps st₀ env (MAP Prod.snd ass) with
                | (st₁, v1) =>
                  match v1 with
                  | .Rval vals => assign_values st₁ env (MAP Prod.fst ass) vals
                  | .Rerr err => (st₁, stmt_result.Rstop (stop.Serr err))) ∧
            (∀ (st₀ : state) (mods invs : List exp) (guard : exp) (env : sem_env) (decrs : List exp) (body : statement),
                evaluate_stmt st₀ env (statement.While guard invs decrs mods body) =
                  if st₀.clock = 0 then (st₀, stmt_result.Rstop (stop.Serr error_result.Rtimeout))
                  else
                    match evaluate_exp (dec_clock st₀) env guard with
                    | (st₁, v2) =>
                      match v2 with
                      | .Rval guard_v =>
                        (if guard_v = value.BoolV False then (st₁, stmt_result.Rcont)
                        else
                          if guard_v = value.BoolV True then
                            match evaluate_stmt st₁ env body with
                            | (st₂, v1) =>
                              match v1 with
                              | .Rcont => evaluate_stmt st₂ env (STOP (statement.While guard invs decrs mods body))
                              | .Rstop stp => (st₂, stmt_result.Rstop stp)
                          else (st₁, stmt_result.Rstop (stop.Serr error_result.Rfail)))
                      | .Rerr err => (st₁, stmt_result.Rstop (stop.Serr err))) ∧
              (∀ (t : type) (st₀ : state) (env : sem_env) (e : exp),
                  evaluate_stmt st₀ env (statement.Print e t) =
                    match evaluate_exp st₀ env e with
                    | (st₁, v2) =>
                      match v2 with
                      | .Rval v =>
                        if ¬value_has_type t v then (st₁, stmt_result.Rstop (stop.Serr error_result.Rfail))
                        else (st₁, stmt_result.Rcont)
                      | .Rerr err => (st₁, stmt_result.Rstop (stop.Serr err))) ∧
                (∀ (st₀ : state) (name : mlstring) (lhss : List lhs_exp) (env : sem_env) (args : List exp),
                    evaluate_stmt st₀ env (statement.MetCall lhss name args) =
                      match get_member name env.prog with
                      | none => (st₀, stmt_result.Rstop (stop.Serr error_result.Rfail))
                      | some v4 =>
                        match v4 with
                        | .Method _ ins _ _ _ _ outs _ body =>
                          (let in_ns := MAP Prod.fst ins;
                          let out_ns := MAP Prod.fst outs;
                          match evaluate_exps st₀ env args with
                          | (st₁, v3) =>
                            match v3 with
                            | .Rval in_vs =>
                              (match set_up_call st₁ in_ns in_vs out_ns with
                              | none => (st₁, stmt_result.Rstop (stop.Serr error_result.Rfail))
                              | some st₂ =>
                                if st₂.clock = 0 then
                                  (restore_caller st₂ st₁, stmt_result.Rstop (stop.Serr error_result.Rtimeout))
                                else
                                  match evaluate_stmt (dec_clock st₂) env body with
                                  | (st₃, v1) =>
                                    match v1 with
                                    | .Rcont =>
                                      (restore_caller st₃ st₁, stmt_result.Rstop (stop.Serr error_result.Rfail))
                                    | .Rstop v2 =>
                                      match v2 with
                                      | .Sret =>
                                        (let st₄ := restore_caller st₃ st₁;
                                        match OPT_MMAP (read_local st₃.locals) out_ns with
                                        | none => (st₄, stmt_result.Rstop (stop.Serr error_result.Rfail))
                                        | some out_vs =>
                                          if ¬LENGTH lhss = LENGTH out_vs then
                                            (st₄, stmt_result.Rstop (stop.Serr error_result.Rfail))
                                          else assign_values st₄ env lhss out_vs)
                                      | .Serr err => (restore_caller st₃ st₁, stmt_result.Rstop (stop.Serr err)))
                            | .Rerr err => (st₁, stmt_result.Rstop (stop.Serr err)))
                        | .Function _ _ _ _ _ _ _ => (st₀, stmt_result.Rstop (stop.Serr error_result.Rfail))) ∧
                  ∀ (st : state) (env : sem_env),
                    evaluate_stmt st env statement.Return = (st, stmt_result.Rstop stop.Sret) := by
  (repeat' apply And.intro) <;> intros
  all_goals (rw [dafny_evaluate.evaluate_stmt])
  all_goals first
    | (repeat' (split <;> (try simp only [dafny_evaluate.Aux.fix_stmt] at *))
       all_goals (try rfl)
       all_goals grind [dafny_evaluate.STOP]
       done)
    | (repeat' (split <;> (try simp only [dafny_evaluate.Aux.fix_stmt] at *) <;> (try simp only [*]))
       all_goals (try rfl)
       all_goals (simp_all; done))

/- HOL4: ∀ck members.
    evaluate_program ck (Program members) =
    if ¬ALL_DISTINCT (MAP member_name members) then (init_state ck,Rstop (Serr Rfail))
    else evaluate_stmt (init_state ck) (mk_env (Program members)) (MetCall [] «Main» []) -/
def evaluate_program : Nat → program → state × stmt_result
  | ck, program.Program members =>
    if ¬ALL_DISTINCT (MAP member_name members) then (init_state ck, stmt_result.Rstop (stop.Serr error_result.Rfail))
    else evaluate_stmt (init_state ck) (mk_env (program.Program members)) (statement.MetCall [] (implode (lit "Main")) [])

end dafny_evaluate
