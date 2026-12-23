import CakeML.Aux.M8PartC.Bounds
/-! Unclipped equations of the `evalSem` evaluator, and an induction principle on (clock, size)
that does not mention an evaluator. -/
noncomputable section
namespace Aux.M8PartC
open Classical HOL ast «namespace» ffi evalSem
open semanticPrimitives hiding state do_eval_init do_eval declare_env reset_env_generation
open evaluate (list_result)
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000

theorem runInd {σ : Type} (ck : σ → Nat) (P0 : σ → sem_env v → List exp → Prop)
    (P1 : σ → sem_env v → v → List (pat × exp) → v → Prop) (P2 : σ → sem_env v → List dec → Prop)
    (hnil : ∀ s env, P0 s env [])
    (hcons : ∀ s env a b es, P0 s env [a] → (∀ t, ck t ≤ ck s → P0 t env (b :: es)) → P0 s env (a :: b :: es))
    (hlit : ∀ s env l, P0 s env [Lit l])
    (hraise : ∀ s env e, P0 s env [e] → P0 s env [Raise e])
    (hhandle : ∀ s env e pes, P0 s env [e] → (∀ t x err, ck t ≤ ck s → P1 t env x pes err) →
      P0 s env [Handle e pes])
    (hcon : ∀ s env cn es, P0 s env (REVERSE es) → P0 s env [Con cn es])
    (hvar : ∀ s env n, P0 s env [Ident n])
    (hfun : ∀ s env x e, P0 s env [Fun x e])
    (happ : ∀ s env o es, P0 s env (REVERSE es) → (∀ t en xs, ck t < ck s → P0 t en xs) →
      (∀ t en ds, ck t < ck s → P2 t en ds) → P0 s env [App o es])
    (hlog : ∀ s env l a b, P0 s env [a] → (∀ t, ck t ≤ ck s → P0 t env [b]) → P0 s env [Log l a b])
    (hif : ∀ s env a b c, P0 s env [a] → (∀ t, ck t ≤ ck s → P0 t env [b]) →
      (∀ t, ck t ≤ ck s → P0 t env [c]) → P0 s env [If a b c])
    (hmat : ∀ s env e pes, P0 s env [e] → (∀ t x err, ck t ≤ ck s → P1 t env x pes err) →
      P0 s env [Mat e pes])
    (hlet : ∀ s env xo a b, P0 s env [a] → (∀ t en, ck t ≤ ck s → P0 t en [b]) → P0 s env [Let xo a b])
    (hletrec : ∀ s env funs e, (∀ en, P0 s en [e]) → P0 s env [Letrec funs e])
    (htan : ∀ s env e t, P0 s env [e] → P0 s env [Tannot e t])
    (hlan : ∀ s env e l, P0 s env [e] → P0 s env [Lannot e l])
    (hopen : ∀ s env p e, (∀ en, P0 s en [e]) → P0 s env [Open p e])
    (hassert : ∀ s env e sa, P0 s env [e] → P0 s env [Assert e sa])
    (mnil : ∀ s env x err, P1 s env x [] err)
    (mcons : ∀ s env x p e pes err, (∀ en, P0 s en [e]) → P1 s env x pes err → P1 s env x ((p,e) :: pes) err)
    (dnil : ∀ s env, P2 s env [])
    (dcons : ∀ s env a b ds, P2 s env [a] → (∀ t en, ck t ≤ ck s → P2 t en (b :: ds)) →
      P2 s env (a :: b :: ds))
    (dlet : ∀ s env l p e, P0 s env [e] → P2 s env [Dlet l p e])
    (dletrec : ∀ s env l funs, P2 s env [Dletrec l funs])
    (dtype : ∀ s env l tds, P2 s env [Dtype l tds])
    (dtab : ∀ s env l a b c, P2 s env [Dtabbrev l a b c])
    (denv : ∀ s env n, P2 s env [Denv n])
    (dexn : ∀ s env l cn ts, P2 s env [Dexn l cn ts])
    (dopen : ∀ s env l p, P2 s env [Dopen l p])
    (dmod : ∀ s env mn ds, P2 s env ds → P2 s env [Dmod mn ds])
    (dlocal : ∀ s env xs ys, P2 s env xs → (∀ t en, ck t ≤ ck s → P2 t en ys) → P2 s env [Dlocal xs ys]) :
    (∀ s env es, P0 s env es) ∧ (∀ s env x pes err, P1 s env x pes err) ∧ (∀ s env ds, P2 s env ds) := by
  have main (n : Nat × Nat) :
      (∀ s env es, (ck s, sizeOf es) = n → P0 s env es) ∧
      (∀ s env x pes err, (ck s, sizeOf pes) = n → P1 s env x pes err) ∧
      (∀ s env ds, (ck s, sizeOf ds) = n → P2 s env ds) := by
    induction n using WellFounded.induction (inferInstanceAs (WellFoundedRelation (Nat × Nat))).wf with
    | h n ih =>
      have eIH (s env es) (h : Prod.Lex (· < ·) (· < ·) (ck s, sizeOf es) n) : P0 s env es :=
        (ih _ h).1 s env es rfl
      have mIH (s env x pes err) (h : Prod.Lex (· < ·) (· < ·) (ck s, sizeOf pes) n) : P1 s env x pes err :=
        (ih _ h).2.1 s env x pes err rfl
      have dIH (s env ds) (h : Prod.Lex (· < ·) (· < ·) (ck s, sizeOf ds) n) : P2 s env ds :=
        (ih _ h).2.2 s env ds rfl
      clear ih
      refine ⟨?_,?_,?_⟩
      · rintro s env (_ | ⟨a, _ | ⟨b,bs⟩⟩) rfl
        · exact hnil s env
        · cases a with
          | Raise e => exact hraise _ _ _ (eIH _ _ _ (Prod.Lex.right _ (by simp)))
          | Handle e pes =>
            exact hhandle _ _ _ _ (eIH _ _ _ (Prod.Lex.right _ (by simp; omega)))
              (fun t x err h => mIH _ _ _ _ _ (_root_.Aux.lex_le h (by simp; omega)))
          | Lit l => exact hlit _ _ _
          | Con cn es =>
            exact hcon _ _ _ _ (eIH _ _ _ (Prod.Lex.right _ (by simp [REVERSE, _root_.Aux.sizeOf_reverse]; omega)))
          | Ident n => exact hvar _ _ _
          | Fun x e => exact hfun _ _ _ _
          | App o es =>
            exact happ _ _ _ _ (eIH _ _ _ (Prod.Lex.right _ (by simp [REVERSE, _root_.Aux.sizeOf_reverse]; omega)))
              (fun t en xs h => eIH _ _ _ (Prod.Lex.left _ _ h)) (fun t en xs h => dIH _ _ _ (Prod.Lex.left _ _ h))
          | Log l a b =>
            exact hlog _ _ _ _ _ (eIH _ _ _ (Prod.Lex.right _ (by simp; omega)))
              (fun t h => eIH _ _ _ (_root_.Aux.lex_le h (by simp; omega)))
          | If a b c =>
            exact hif _ _ _ _ _ (eIH _ _ _ (Prod.Lex.right _ (by simp; omega)))
              (fun t h => eIH _ _ _ (_root_.Aux.lex_le h (by simp; omega)))
              (fun t h => eIH _ _ _ (_root_.Aux.lex_le h (by simp; omega)))
          | Mat e pes =>
            exact hmat _ _ _ _ (eIH _ _ _ (Prod.Lex.right _ (by simp; omega)))
              (fun t x err h => mIH _ _ _ _ _ (_root_.Aux.lex_le h (by simp; omega)))
          | Let xo a b =>
            exact hlet _ _ _ _ _ (eIH _ _ _ (Prod.Lex.right _ (by simp; omega)))
              (fun t en h => eIH _ _ _ (_root_.Aux.lex_le h (by simp; omega)))
          | Letrec funs e => exact hletrec _ _ _ _ (fun en => eIH _ _ _ (Prod.Lex.right _ (by simp; omega)))
          | Tannot e t => exact htan _ _ _ _ (eIH _ _ _ (Prod.Lex.right _ (by simp; omega)))
          | Lannot e t => exact hlan _ _ _ _ (eIH _ _ _ (Prod.Lex.right _ (by simp; omega)))
          | Open p e => exact hopen _ _ _ _ (fun en => eIH _ _ _ (Prod.Lex.right _ (by simp; omega)))
          | Assert e sa => exact hassert _ _ _ _ (eIH _ _ _ (Prod.Lex.right _ (by simp; omega)))
        · have := _root_.Aux.list_sizeOf_pos bs
          exact hcons _ _ _ _ _ (eIH _ _ _ (Prod.Lex.right _ (by simp; omega)))
            (fun t h => eIH _ _ _ (_root_.Aux.lex_le h (by simp; omega)))
      · rintro s env x (_ | ⟨⟨p,e⟩,pes⟩) err rfl
        · exact mnil _ _ _ _
        · have := _root_.Aux.list_sizeOf_pos pes
          exact mcons _ _ _ _ _ _ _ (fun en => eIH _ _ _ (Prod.Lex.right _ (by simp; omega)))
            (mIH _ _ _ _ _ (Prod.Lex.right _ (by simp; omega)))
      · rintro s env (_ | ⟨a, _ | ⟨b,bs⟩⟩) rfl
        · exact dnil s env
        · cases a with
          | Dlet l p e => exact dlet _ _ _ _ _ (eIH _ _ _ (Prod.Lex.right _ (by simp; omega)))
          | Dletrec l funs => exact dletrec _ _ _ _
          | Dtype l tds => exact dtype _ _ _ _
          | Dtabbrev l a b c => exact dtab _ _ _ _ _ _
          | Dexn l cn ts => exact dexn _ _ _ _ _
          | Dmod mn ds => exact dmod _ _ _ _ (dIH _ _ _ (Prod.Lex.right _ (by simp; omega)))
          | Dlocal xs ys =>
            exact dlocal _ _ _ _ (dIH _ _ _ (Prod.Lex.right _ (by simp; omega)))
              (fun t en h => dIH _ _ _ (_root_.Aux.lex_le h (by simp; omega)))
          | Denv n => exact denv _ _ _
          | Dopen l p => exact dopen _ _ _ _
        · have := _root_.Aux.list_sizeOf_pos bs
          exact dcons _ _ _ _ _ (dIH _ _ _ (Prod.Lex.right _ (by simp; omega)))
            (fun t en h => dIH _ _ _ (_root_.Aux.lex_le h (by simp; omega)))
  exact ⟨fun s env es => (main _).1 s env es rfl, fun s env x pes err => (main _).2.1 s env x pes err rfl,
    fun s env ds => (main _).2.2 s env ds rfl⟩

variable {φ : Type}

theorem evalClock {s t : state φ} {env es r} (h : evaluate s env es = (t,r)) : t.clock ≤ s.clock := by
  have := ((bounds _).1 s env es rfl).1
  rw [h] at this; exact this
theorem matchClock {s t : state φ} {env x pes err r} (h : evaluate_match s env x pes err = (t,r)) :
    t.clock ≤ s.clock := by
  have := ((bounds _).2.1 s env x pes err rfl).1
  rw [h] at this; exact this
theorem decsClock {s t : state φ} {env ds r} (h : evaluate_decs s env ds = (t,r)) : t.clock ≤ s.clock := by
  have := (bounds _).2.2 s env ds rfl
  rw [h] at this; exact this

theorem resFields (vs : List v) (s : state φ) :
    (do_eval_res vs s).1.clock = s.clock ∧ (do_eval_res vs s).1.ffi = s.ffi := by
  unfold do_eval_res
  repeat' first | exact ⟨rfl,rfl⟩ | split

theorem unclipRes (s : state φ) (vs : List v) : fix_clock s (do_eval_res vs s) = do_eval_res vs s :=
  unclip _ _ (Nat.le_of_eq (resFields vs s).1)

theorem stepCons (s : state φ) env a b es : evaluate s env (a :: b :: es) =
    match evaluate s env [a] with
    | (t, Rval x) =>
      match evaluate t env (b :: es) with
      | (u, Rval vs) => (u, Rval (HD x :: vs))
      | (u, Rerr e) => (u, Rerr e)
    | (t, Rerr e) => (t, Rerr e) := by
  rw [evaluate]
  split <;> rename_i h <;> rw [unclipEval] at h <;> simp only [h]
  rfl

theorem stepHandle (s : state φ) env e pes : evaluate s env [Handle e pes] =
    match evaluate s env [e] with
    | (t, Rval x) => (t, Rval x)
    | (t, Rerr (Rraise x)) =>
      if can_pmatch_all env.c t.refs (MAP Prod.fst pes) x then evaluate_match t env x pes x
      else (t, Rerr (Rabort Rtype_error))
    | (t, Rerr (Rabort a)) => (t, Rerr (Rabort a)) := by
  rw [evaluate]
  split <;> rename_i h <;> rw [unclipEval] at h <;> simp only [h]

theorem stepLog (s : state φ) env l a b : evaluate s env [Log l a b] =
    match evaluate s env [a] with
    | (t, Rval x) =>
      match do_log l (HD x) b with
      | none => (t, Rerr (Rabort Rtype_error))
      | some (Exp e) => evaluate t env [b]
      | some (Val y) => (t, Rval [y])
    | (t, Rerr e) => (t, Rerr e) := by
  rw [evaluate]
  split
  · rename_i h; rw [unclipEval] at h; simp only [h]
    split <;> rename_i h <;> simp only [h]
    rw [_root_.Aux.do_log_exp h]
  · rename_i h; rw [unclipEval] at h; simp only [h]

theorem stepIf (s : state φ) env a b c : evaluate s env [If a b c] =
    match evaluate s env [a] with
    | (t, Rval x) =>
      match do_if (HD x) b c with
      | none => (t, Rerr (Rabort Rtype_error))
      | some e => evaluate t env [e]
    | (t, Rerr e) => (t, Rerr e) := by
  rw [evaluate]
  split
  · rename_i h; rw [unclipEval] at h; simp only [h]
    split <;> rename_i h <;> simp only [h]
  · rename_i h; rw [unclipEval] at h; simp only [h]

theorem stepMat (s : state φ) env e pes : evaluate s env [Mat e pes] =
    match evaluate s env [e] with
    | (t, Rval x) =>
      if can_pmatch_all env.c t.refs (MAP Prod.fst pes) (HD x) then evaluate_match t env (HD x) pes bind_exn_v
      else (t, Rerr (Rabort Rtype_error))
    | (t, Rerr e) => (t, Rerr e) := by
  rw [evaluate]
  split <;> rename_i h <;> rw [unclipEval] at h <;> simp only [h]

theorem stepLet (s : state φ) env xo a b : evaluate s env [Let xo a b] =
    match evaluate s env [a] with
    | (t, Rval x) => evaluate t { env with v := nsOptBind xo (HD x) env.v } [b]
    | (t, Rerr e) => (t, Rerr e) := by
  rw [evaluate]
  split <;> rename_i h <;> rw [unclipEval] at h <;> simp only [h]

theorem stepDecs (s : state φ) env a b ds : evaluate_decs s env (a :: b :: ds) =
    match evaluate_decs s env [a] with
    | (t, Rval x) =>
      match evaluate_decs t (extend_dec_env x env) (b :: ds) with
      | (u, r) => (u, combine_dec_result x r)
    | (t, Rerr e) => (t, Rerr e) := by
  rw [evaluate_decs]
  split <;> rename_i h <;> rw [unclipDecs] at h <;> simp only [h]

theorem stepLocal (s : state φ) env xs ys : evaluate_decs s env [Dlocal xs ys] =
    match evaluate_decs s env xs with
    | (t, Rval x) => evaluate_decs t (extend_dec_env x env) ys
    | (t, Rerr e) => (t, Rerr e) := by
  rw [evaluate_decs]
  split <;> rename_i h <;> rw [unclipDecs] at h <;> simp only [h]

/-- What `App` does with the values of its arguments. -/
def applyOp (o : op) (vs : List v) (t : state φ) : state φ × result (List v) v :=
  if o = Opapp then
    match do_opapp vs with
    | some (en, e) =>
      if t.clock = 0 then (t, Rerr (Rabort Rtimeout_error)) else evaluate (dec_clock t) en [e]
    | none => (t, Rerr (Rabort Rtype_error))
  else if o = ThunkOp ForceThunk then
    match dest_thunk vs t.refs with
    | BadRef => (t, Rerr (Rabort Rtype_error))
    | NotThunk => (t, Rerr (Rabort Rtype_error))
    | IsThunk Evaluated x => (t, Rval [x])
    | IsThunk NotEvaluated f =>
      match do_opapp [f, Conv none []] with
      | some (en, e) =>
        if t.clock = 0 then (t, Rerr (Rabort Rtimeout_error))
        else
          match evaluate (dec_clock t) en [e] with
          | (u, Rval xs) =>
            match update_thunk vs u.refs xs with
            | none => (u, Rerr (Rabort Rtype_error))
            | some refs => ({ u with refs := refs }, Rval xs)
          | (u, Rerr e) => (u, Rerr e)
      | none => (t, Rerr (Rabort Rtype_error))
  else if o = Eval then
    match do_eval_init vs t.eval_state (itself.the_value : itself φ) with
    | some es => ({ t with eval_state := some es }, Rval [Conv none []])
    | none =>
      match do_eval_fail vs t.eval_state with
      | some x =>
        ({t with ptr_eq_oracle :=
            eval_fail_ptr_eq vs t.eval_state t.refs t.ptr_eq_oracle (itself.the_value : itself φ)}, Rval [x])
      | none =>
        match do_eval_res vs t with
        | (u, Rval (en, ds)) =>
          if u.clock = 0 then (u, Rerr (Rabort Rtimeout_error))
          else
            match evaluate_decs (dec_clock u) en ds with
            | (w, Rval en') =>
              match declare_env w.eval_state (extend_dec_env en' en) with
              | some (x, es) =>
                ({ w with eval_state := reset_env_generation t.eval_state es }, Rval [eval_result t.eval_state x])
              | none => (w, Rerr (Rabort Rtype_error))
            | (w, Rerr (Rabort a)) => (w, Rerr (Rabort a))
            | (w, Rerr (Rraise x)) =>
              ({ w with eval_state := reset_env_generation t.eval_state w.eval_state }, Rerr (Rraise x))
        | (u, Rerr e) => (u, Rerr e)
  else if o = PtrEq then
    match vs with
    | [a, b] =>
      match do_eq a b with
      | Eq_type_error => (t, Rerr (Rabort Rtype_error))
      | Eq_val b =>
        ({ t with ptr_eq_oracle := UPDATE 0 (misc.shift_seq 1 (t.ptr_eq_oracle 0)) t.ptr_eq_oracle },
          Rval [Boolv (b ∧ t.ptr_eq_oracle 0 0)])
    | _ => (t, Rerr (Rabort Rtype_error))
  else
    match do_app (t.refs, t.ffi) o vs with
    | none => (t, Rerr (Rabort Rtype_error))
    | some ((refs, f), r) => ({ t with refs := refs, ffi := f }, list_result r)

theorem stepApp (s : state φ) env o es : evaluate s env [App o es] =
    match evaluate s env (REVERSE es) with
    | (t, Rval vs) => applyOp o (REVERSE vs) t
    | (t, Rerr e) => (t, Rerr e) := by
  rw [evaluate]
  split
  · rename_i st' vs h; rw [unclipEval] at h; simp only [h]
    unfold applyOp
    by_cases h1 : o = Opapp
    · simp only [h1, if_true]
      rfl
    · simp only [h1, if_false]
      by_cases h2 : o = ThunkOp ForceThunk
      · simp only [h2, if_true]
        rfl
      · simp only [h2, if_false]
        by_cases h3 : o = Eval
        · simp only [h3, if_true]
          cases do_eval_init (REVERSE vs) st'.eval_state (itself.the_value : itself φ) with
          | some x => rfl
          | none =>
            dsimp only
            cases do_eval_fail (REVERSE vs) st'.eval_state with
            | some x => rfl
            | none =>
              dsimp only
              split
              · rename_i h4; rw [unclipRes] at h4; simp only [h4]
                split
                · rfl
                · simp only [unclipDecs]
                  generalize evaluate_decs (dec_clock _) _ _ = r
                  rcases r with ⟨u, x | x | a⟩ <;> rfl
              · rename_i h4; rw [unclipRes] at h4; simp only [h4]
        · simp only [h3, if_false]
          rfl
  · rename_i hne
    rw [unclipEval] at hne ⊢
    generalize evaluate s env (REVERSE es) = r at hne ⊢
    rcases r with ⟨st', vs | e⟩
    · exact absurd rfl (hne st' vs)
    · rfl

end Aux.M8PartC
